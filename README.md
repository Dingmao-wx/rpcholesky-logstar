# Optimal Pivot Complexity of Randomly Pivoted Cholesky

The paper proves that the original algorithm reaches a `1 + ε` relative expected trace error in `O(r/ε)` pivots for any positive semidefinite matrix.

- [Paper](paper/main.pdf)
- [Lean project](lean/README.md)
- [Earlier log-star version](https://github.com/Dingmao-wx/rpcholesky-logstar/tree/a3020eb9df4beb16c16daf3fe992ea572d998823)

The Lean project checks finite counting lemmas and discrete trace bounds. The probabilistic starting estimate is proved in the paper, and its formalization remains open.
