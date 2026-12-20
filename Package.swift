// swift-tools-version: 6.0
import PackageDescription

let package = Package(
    name: "tla-swift",
    platforms: [
        .macOS(.v14)
    ],
    products: [
        .executable(name: "tla-swift", targets: ["TLACLI"]),
        .library(name: "TLACore", targets: ["TLACore"]),
        .library(name: "TLASANY", targets: ["TLASANY"]),
        .library(name: "SwiftFrontend", targets: ["SwiftFrontend"]),
    ],
    dependencies: [
        .package(url: "https://github.com/swiftlang/swift-syntax.git", from: "600.0.0"),
    ],
    targets: [
        .target(
            name: "TLACore"
        ),
        .target(
            name: "TLASANY",
            dependencies: ["TLACore"]
        ),
        .target(
            name: "SwiftFrontend",
            dependencies: [
                "TLACore",
                .product(name: "SwiftSyntax", package: "swift-syntax"),
                .product(name: "SwiftParser", package: "swift-syntax"),
            ]
        ),
        .executableTarget(
            name: "TLACLI",
            dependencies: [
                "TLACore",
                "TLASANY",
                "SwiftFrontend",
            ]
        ),
        .testTarget(
            name: "TLACoreTests",
            dependencies: ["TLACore"]
        ),
        .testTarget(
            name: "TLASANYTests",
            dependencies: ["TLASANY", "TLACore"]
        ),
        .testTarget(
            name: "SwiftFrontendTests",
            dependencies: ["SwiftFrontend", "TLASANY", "TLACore"]
        ),
        .testTarget(
            name: "TLAConformanceTests",
            dependencies: ["TLASANY", "TLACore", "SwiftFrontend"]
        ),
    ]
)
