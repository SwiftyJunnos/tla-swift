import Foundation
import SwiftFrontend
import TLACore
import TLASANY

private struct CLIConfig {
    enum Command {
        case check
        case transpile
        case help
    }

    var command: Command = .check
    var filePath: String?
    var cfgPath: String?
    var maxStates: Int = 100_000
    var maxDepth: Int = 200
    var checkDeadlock: Bool? = nil
    var emitTLA: Bool = false
    var jsonOutput: Bool = false
    var useDirectSwiftEngine: Bool = false
    var outDir: String?
}

private func printHelp() {
    let text = """
    tla-swift — JVM-free TLA+ model checker (SANY + TLC) & Swift verifier

    USAGE:
      tla-swift [check] <file.tla | file.swift> [options]
      tla-swift transpile <file.swift> [--out-dir <dir>]

    OPTIONS:
      --cfg <file.cfg>    Explicit TLC configuration file (auto-discovers <Name>.cfg for .tla)
      --max-states <N>    Maximum distinct states to explore (default: 100000)
      --max-depth <N>     Maximum BFS depth to explore (default: 200)
      --check-deadlock    Enable deadlock checking
      --no-deadlock       Disable deadlock checking
      --emit-tla          Print generated .tla specification for .swift input
      --direct            Check .swift with direct IR evaluator instead of TLA+ pipeline
      --json              Output machine-readable JSON
      --out-dir <dir>     Write <Module>.tla and <Module>.cfg to <dir> (transpile)
      -h, --help          Show this help message

    SWIFT ANNOTATIONS (in comments):
      // @domain <param> in <expr>   Finite domain for an action parameter
      // @fair                       Weak fairness WF_vars(action)
      // @eventually                 Liveness property <>P
      // @alwaysEventually           Liveness property []<>P
      // @eventuallyAlways           Liveness property <>[]P
      // @action / @invariant        Explicitly classify a function
    """
    print(text)
}

private func parseArgs(_ args: [String]) throws -> CLIConfig {
    var config = CLIConfig()
    var i = 1
    if args.count <= 1 {
        config.command = .help
        return config
    }

    while i < args.count {
        let arg = args[i]
        switch arg {
        case "-h", "--help":
            config.command = .help
            return config
        case "check":
            config.command = .check
        case "transpile":
            config.command = .transpile
        case "--check-deadlock":
            config.checkDeadlock = true
        case "--no-deadlock":
            config.checkDeadlock = false
        case "--emit-tla":
            config.emitTLA = true
        case "--direct":
            config.useDirectSwiftEngine = true
        case "--json":
            config.jsonOutput = true
        case "--cfg":
            i += 1
            guard i < args.count else { throw FrontendError("--cfg requires a file path") }
            config.cfgPath = args[i]
        case "--max-states":
            i += 1
            guard i < args.count, let n = Int(args[i]), n > 0 else {
                throw FrontendError("--max-states requires a positive integer")
            }
            config.maxStates = n
        case "--max-depth":
            i += 1
            guard i < args.count, let n = Int(args[i]), n > 0 else {
                throw FrontendError("--max-depth requires a positive integer")
            }
            config.maxDepth = n
        case "--out-dir":
            i += 1
            guard i < args.count else { throw FrontendError("--out-dir requires a directory path") }
            config.outDir = args[i]
        default:
            if arg.hasPrefix("-") {
                throw FrontendError("Unknown option '\(arg)'")
            }
            if config.filePath == nil {
                config.filePath = arg
            } else {
                throw FrontendError("Unexpected extra argument '\(arg)'")
            }
        }
        i += 1
    }
    return config
}

private func formatTLCTrace(_ trace: [TLCTraceStep], lassoLoopStart: Int? = nil) -> String {
    var lines: [String] = []
    for step in trace {
        let label = step.action ?? "<Init>"
        let marker = (lassoLoopStart == step.stepIndex) ? "  <-- cycle starts here" : ""
        lines.append("  Step \(step.stepIndex)  \(label)\(marker)")
        if step.stepIndex == 0 {
            for key in step.state.sortedKeys {
                if let val = step.state[key] {
                    lines.append("    \(key) = \(val)")
                }
            }
        } else if step.changes.isEmpty {
            lines.append("    (stuttering / no state change)")
        } else {
            for change in step.changes {
                let oldStr = change.old?.description ?? "nil"
                let newStr = change.new?.description ?? "nil"
                lines.append("    \(change.name): \(oldStr) -> \(newStr)")
            }
        }
    }
    if let loop = lassoLoopStart {
        lines.append("  Back to Step \(loop)")
    }
    return lines.joined(separator: "\n")
}

private func formatStats(_ stats: CheckStats) -> String {
    let ms = String(format: "%.2f", stats.durationMs)
    return "\(stats.distinctStates) distinct state(s), \(stats.transitionsEvaluated) transition(s), max depth \(stats.maxDepthReached) (\(ms) ms)"
}

private func printTLCJSON(moduleName: String, result: TLCResult, emitted: EmittedTLA?) {
    var payload: [String: Any] = [
        "module": moduleName,
        "stats": [
            "distinctStates": result.stats.distinctStates,
            "transitionsEvaluated": result.stats.transitionsEvaluated,
            "maxDepthReached": result.stats.maxDepthReached,
            "durationMs": result.stats.durationMs,
        ],
    ]

    func serializeTrace(_ trace: [TLCTraceStep]) -> [[String: Any]] {
        trace.map { step in
            var stateObj: [String: Any] = [:]
            for k in step.state.sortedKeys {
                if let v = step.state[k] { stateObj[k] = v.toJSONObject() }
            }
            return [
                "step": step.stepIndex,
                "action": step.action ?? "<Init>",
                "state": stateObj,
            ]
        }
    }

    switch result {
    case .passed:
        payload["status"] = "passed"
    case .invariantViolation(let inv, let trace, _):
        payload["status"] = "invariant_violation"
        payload["invariant"] = inv
        payload["trace"] = serializeTrace(trace)
    case .propertyViolation(let prop, let trace, let loopStart, _):
        payload["status"] = "property_violation"
        payload["property"] = prop
        payload["trace"] = serializeTrace(trace)
        if let loopStart { payload["lassoLoopStart"] = loopStart }
    case .deadlock(let trace, _):
        payload["status"] = "deadlock"
        payload["trace"] = serializeTrace(trace)
    case .error(let err, let trace, _):
        payload["status"] = "error"
        payload["error"] = err.description
        payload["trace"] = serializeTrace(trace)
    case .limitReached(let reason, _):
        payload["status"] = "limit_reached"
        payload["reason"] = reason.description
    }

    if let emitted {
        payload["tla"] = emitted.tlaSource
        payload["cfg"] = emitted.cfgSource
    }

    if let data = try? JSONSerialization.data(withJSONObject: payload, options: [.prettyPrinted, .sortedKeys]),
       let str = String(data: data, encoding: .utf8) {
        print(str)
    }
}

private func reportTLCResult(
    moduleName: String,
    tlcConfig: TLCConfig,
    result: TLCResult,
    emitted: EmittedTLA?,
    jsonOutput: Bool
) -> Int32 {
    if jsonOutput {
        printTLCJSON(moduleName: moduleName, result: result, emitted: emitted)
        switch result {
        case .passed, .limitReached: return 0
        case .invariantViolation, .propertyViolation, .deadlock: return 1
        case .error: return 2
        }
    }

    if let emitted {
        print(emitted.tlaSource)
    }

    switch result {
    case .passed(let stats):
        print("PASS  \(moduleName)")
        if !tlcConfig.invariants.isEmpty {
            print("  Invariants: \(tlcConfig.invariants.joined(separator: ", "))")
        }
        if !tlcConfig.properties.isEmpty {
            print("  Properties: \(tlcConfig.properties.joined(separator: ", "))")
        }
        print("  Explored:   \(formatStats(stats))")
        return 0

    case .invariantViolation(let inv, let trace, let stats):
        print("FAIL  Invariant '\(inv)' violated in \(moduleName)")
        print("  Shortest counterexample (\(max(0, trace.count - 1)) step(s)):")
        print(formatTLCTrace(trace))
        print("  Explored:   \(formatStats(stats))")
        return 1

    case .propertyViolation(let prop, let trace, let loopStart, let stats):
        print("FAIL  Temporal property '\(prop)' violated in \(moduleName)")
        print("  Counterexample trace:")
        print(formatTLCTrace(trace, lassoLoopStart: loopStart))
        print("  Explored:   \(formatStats(stats))")
        return 1

    case .deadlock(let trace, let stats):
        print("FAIL  Deadlock reached in \(moduleName)")
        print("  Shortest trace (\(max(0, trace.count - 1)) step(s)):")
        print(formatTLCTrace(trace))
        print("  Explored:   \(formatStats(stats))")
        return 1

    case .error(let err, let trace, let stats):
        print("ERROR \(err)")
        if !trace.isEmpty {
            print("  Trace to error:")
            print(formatTLCTrace(trace))
        }
        print("  Explored:   \(formatStats(stats))")
        return 2

    case .limitReached(let reason, let stats):
        print("WARN  \(reason) in \(moduleName) (no violations found within bound)")
        print("  Explored:   \(formatStats(stats))")
        return 0
    }
}

private func runTLAFile(path: String, config: CLIConfig) -> Int32 {
    let tlaSource: String
    do {
        tlaSource = try String(contentsOfFile: path, encoding: .utf8)
    } catch {
        fputs("error: Could not read '\(path)': \(error.localizedDescription)\n", stderr)
        return 2
    }

    let module: TLAModule
    do {
        module = try TLAParser().parseModule(source: tlaSource, fileName: path)
    } catch {
        fputs("\(error)\n", stderr)
        return 2
    }

    var tlcConfig = TLCConfig()
    let resolvedCfgPath: String?
    if let explicit = config.cfgPath {
        resolvedCfgPath = explicit
    } else {
        let candidate = URL(fileURLWithPath: path).deletingPathExtension().appendingPathExtension("cfg").path
        resolvedCfgPath = FileManager.default.fileExists(atPath: candidate) ? candidate : nil
    }

    if let cfgPath = resolvedCfgPath {
        do {
            let cfgSource = try String(contentsOfFile: cfgPath, encoding: .utf8)
            tlcConfig = try TLCConfigParser().parse(source: cfgSource, fileName: cfgPath)
        } catch {
            fputs("\(error)\n", stderr)
            return 2
        }
    }

    let options = TLCOptions(
        maxStates: config.maxStates,
        maxDepth: config.maxDepth,
        checkDeadlock: config.checkDeadlock
    )
    let result = TLCEngine().check(module: module, config: tlcConfig, options: options)
    return reportTLCResult(
        moduleName: module.name,
        tlcConfig: tlcConfig,
        result: result,
        emitted: nil,
        jsonOutput: config.jsonOutput
    )
}

private func runSwiftFile(path: String, config: CLIConfig) -> Int32 {
    let source: String
    do {
        source = try String(contentsOfFile: path, encoding: .utf8)
    } catch {
        fputs("error: Could not read '\(path)': \(error.localizedDescription)\n", stderr)
        return 2
    }

    let spec: Spec
    do {
        spec = try SwiftSpecParser().parse(source: source, fileName: path)
    } catch {
        fputs("\(error)\n", stderr)
        return 2
    }

    let emitted = TLAEmitter().emit(spec)

    if config.command == .transpile {
        if let outDir = config.outDir {
            do {
                let dirURL = URL(fileURLWithPath: outDir, isDirectory: true)
                try FileManager.default.createDirectory(at: dirURL, withIntermediateDirectories: true)
                let tlaURL = dirURL.appendingPathComponent("\(emitted.moduleName).tla")
                let cfgURL = dirURL.appendingPathComponent("\(emitted.moduleName).cfg")
                try emitted.tlaSource.write(to: tlaURL, atomically: true, encoding: .utf8)
                try emitted.cfgSource.write(to: cfgURL, atomically: true, encoding: .utf8)
                print("Wrote \(tlaURL.path)")
                print("Wrote \(cfgURL.path)")
                return 0
            } catch {
                fputs("error: Failed to write output files: \(error.localizedDescription)\n", stderr)
                return 2
            }
        } else {
            print(emitted.tlaSource, terminator: "")
            return 0
        }
    }

    // Unified default: transpile Swift -> TLA+ -> TLASANY -> TLCEngine (guarantees 1:1 parity with .tla!)
    if !config.useDirectSwiftEngine {
        do {
            let module = try TLAParser().parseModule(source: emitted.tlaSource, fileName: "\(emitted.moduleName).tla")
            let tlcConfig = try TLCConfigParser().parse(source: emitted.cfgSource, fileName: "\(emitted.moduleName).cfg")
            let options = TLCOptions(
                maxStates: config.maxStates,
                maxDepth: config.maxDepth,
                checkDeadlock: config.checkDeadlock ?? false
            )
            let result = TLCEngine().check(module: module, config: tlcConfig, options: options)
            return reportTLCResult(
                moduleName: module.name,
                tlcConfig: tlcConfig,
                result: result,
                emitted: config.emitTLA ? emitted : nil,
                jsonOutput: config.jsonOutput
            )
        } catch {
            // Fall back cleanly only if direct mode requested; otherwise report SANY error
            fputs("error: Generated TLA+ failed to parse: \(error)\n", stderr)
            return 2
        }
    }

    // Legacy direct IR engine (`--direct`)
    let directOpts = CheckOptions(
        maxStates: config.maxStates,
        maxDepth: config.maxDepth,
        checkDeadlock: config.checkDeadlock ?? false
    )
    let result = ModelChecker().check(spec, options: directOpts)
    switch result {
    case .passed(let stats):
        print("PASS  \(spec.moduleName) (direct)")
        print("  Explored: \(formatStats(stats))")
        return 0
    case .invariantViolation(let inv, _, let stats):
        print("FAIL  Invariant '\(inv)' violated in \(spec.moduleName) (direct)")
        print("  Explored: \(formatStats(stats))")
        return 1
    case .deadlock(_, let stats):
        print("FAIL  Deadlock in \(spec.moduleName) (direct)")
        print("  Explored: \(formatStats(stats))")
        return 1
    case .evaluationError(let err, _, _, _):
        print("ERROR \(err)")
        return 2
    case .limitReached(let reason, let stats):
        print("WARN  \(reason)")
        print("  Explored: \(formatStats(stats))")
        return 0
    }
}

private func run() -> Int32 {
    let config: CLIConfig
    do {
        config = try parseArgs(CommandLine.arguments)
    } catch {
        fputs("\(error)\n", stderr)
        return 2
    }

    if config.command == .help {
        printHelp()
        return 0
    }

    guard let filePath = config.filePath else {
        fputs("error: Missing input .tla or .swift file path.\n", stderr)
        printHelp()
        return 2
    }

    if filePath.hasSuffix(".tla") {
        if config.command == .transpile {
            fputs("error: 'transpile' expects a .swift file.\n", stderr)
            return 2
        }
        return runTLAFile(path: filePath, config: config)
    } else {
        return runSwiftFile(path: filePath, config: config)
    }
}

exit(run())
