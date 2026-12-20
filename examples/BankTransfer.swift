// Idiomatic Swift struct style with finite-domain parameterized actions.
// Expected: PASS — money is conserved and neither account overdrafts.

struct BankTransfer {
    var alice = 100
    var bob = 100

    // @domain amount in [10, 25, 50, 100]
    mutating func transferToBob(amount: Int) {
        guard alice >= amount else { return }
        alice -= amount
        bob += amount
    }

    // @domain amount in [10, 25, 50, 100]
    mutating func transferToAlice(amount: Int) {
        guard bob >= amount else { return }
        bob -= amount
        alice += amount
    }

    func totalConserved() -> Bool {
        alice + bob == 200
    }

    func noOverdraft() -> Bool {
        alice >= 0 && bob >= 0
    }
}
