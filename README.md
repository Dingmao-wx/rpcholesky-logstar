# Optimal Pivot Complexity of Randomly Pivoted Cholesky

For every positive semidefinite matrix, the original diagonal sampling rule achieves a relative expected trace error of at most `1 + ε` in `O(r/ε)` pivots.

- [Paper](paper/main.pdf)
- [Lean proofs and build instructions](lean/README.md)
- [Earlier log-star bound](https://github.com/Dingmao-wx/rpcholesky-logstar/tree/a3020eb9df4beb16c16daf3fe992ea572d998823)

Lean checks the discrete proof starting from equation (3.1). The probability estimate in (3.1) is proved in the paper.
