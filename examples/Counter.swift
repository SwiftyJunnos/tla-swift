// Top-level script style (mirrors tla-ts hello world).
// Expected: FAIL — `small` is violated in 3 steps when `count` reaches 3.

var count = 0

func increment() {
    count += 1
}

func small() -> Bool {
    count < 3
}
