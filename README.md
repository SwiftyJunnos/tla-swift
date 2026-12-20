# tla-swift

A JVM-free **TLA+ model checker (SANY + TLC)** and **Swift formal verifier**, written in Swift 6.

Inspired by [`tla-ts`](https://github.com/aidenybai/tla-ts), `tla-swift` runs both native `.tla` + `.cfg` specifications and `.swift` state machines through the same TLA+ engine — supporting relational `Init`/`Next` solving, standard TLA+ modules, BFS shortest-counterexample safety checking, and **Tarjan SCC liveness & fairness (`WF_`/`SF_`, `<>`, `[]<>`, `<>[]`, `~>`)**.

## Installation (Swift Package Manager)

Add `tla-swift` to your `Package.swift`:

```swift
dependencies: [
    .package(url: "https://github.com/SwiftyJunnos/tla-swift.git", from: "0.1.0"),
]
```

Available products:
- `TLACore` — TLA+ value model, relational `Init`/`Next` solver, BFS safety & Tarjan SCC liveness/fairness engine (zero external dependencies)
- `TLASANY` — TLA+ lexer, indentation-aware parser, and `.cfg` parser
- `SwiftFrontend` — `SwiftSyntax`-based `.swift` → TLA+ frontend
- `tla-swift` — CLI executable

## Quick Start

Run native TLA+ specifications (auto-discovers sibling `.cfg`, or pass `--cfg`):

```bash
swift run tla-swift examples/tla/DieHard.tla
swift run tla-swift examples/tla/TwoPhase.tla
swift run tla-swift examples/tla/Peterson.tla
```

Run Swift specifications (transpiled to TLA+ and verified by the same `TLASANY` + `TLCEngine` pipeline):

```bash
swift run tla-swift examples/Counter.swift
swift run tla-swift examples/BankTransfer.swift
swift run tla-swift examples/CoupleSyncBug.swift
```

Emit `.tla` and `.cfg` files or machine-readable JSON:

```bash
swift run tla-swift transpile examples/BankTransfer.swift --out-dir ./out
swift run tla-swift check examples/tla/DieHard.tla --json
```

## Architecture

```
.swift ──► [SwiftFrontend] ──► .tla + .cfg ──┐
                                             ▼
.tla + .cfg ──────────────────────────► [TLASANY]
                                             │
                                             ▼
                                     [TLACore / TLCEngine]
```

- **`TLASANY`**: TLA+ lexer (prose/header/footer stripping, nested `(* *)` comments), column-sensitive aligned `/\`·`\/` junction-list parser, and `.cfg` parser (`SPECIFICATION`, `INIT`, `NEXT`, `CONSTANT`/`CONSTANTS`, `INVARIANT`, `PROPERTY`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `CHECK_DEADLOCK`).
- **`TLACore`**:
  - `TLAValue`: canonical deterministic `Int`, `Bool`, `String`, `ModelValue`, sorted `Set`, 1-indexed `Tuple`, and unified `Function`/Record representation.
  - `TLCEvaluator`: relational `Init`/`Next` solver (`x'`, `UNCHANGED`, `[A]_v`, `<<A>>_v`, `EXCEPT` with `@`, `SUBSET`, `UNION`, `CHOOSE`, `CASE`, `LET/IN`, `ENABLED`) and standard modules (`Integers`, `Naturals`, `Sequences`, `FiniteSets`, `TLC`, `Bags`).
  - `TLCEngine`: multi-initial-state BFS safety checker + iterative **Tarjan SCC** liveness/fairness checker (`WF_v(A)`, `SF_v(A)`, universal fairness `\A p \in S : WF_v(A(p))`, `[]P`, `<>P`, `[]<>P`, `<>[]P`, `P ~> Q`, lasso counterexample traces).
- **`SwiftFrontend`**: `SwiftSyntax` frontend supporting top-level & `struct`/`actor`/`class` specs, `enum` automatic finite domains, `switch`, `guard`, `// @domain`, `// @fair`, `// @eventually`, `// @alwaysEventually`, `// @eventuallyAlways`.
- **`TLAConformanceTests`**: Conformance suite verifying classic TLA+ / TLC benchmarks (`DieHard` 16 states / 6-step solution, `HourClock` 12 initial states + `WF`, `TwoPhase` 3 RMs = 288 states, `Peterson` safety + `~>` starvation-freedom, `WF` vs `SF` exactness, standard module operators, and Swift → TLA+ round-trip parity).
