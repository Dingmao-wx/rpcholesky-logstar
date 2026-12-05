# Lean checks for Optimal Pivot Complexity of Randomly Pivoted Cholesky

Install [Elan](https://github.com/leanprover/elan). From this directory, build with Lean 4.19.0 and the pinned Mathlib revision. On Windows, use Git Bash and an ASCII-only checkout path.

```sh
lake exe cache get
lake build
```

| Source file | Verified result |
| --- | --- |
| `src/DoubleProjectionWindowScalar.lean` | Scalar inequalities for the overlap energy and window cutoff |
| `src/DoubleProjectionFinite.lean` | Weighted overlap under perturbation and existence of a good finite candidate with a small count |
| `src/OptimalRPCholeskyColdMoment.lean` | For a positive semidefinite real or complex matrix with unit rank-r tail trace, the expected r-th trace moment after 2r original pivots is at most `(2r)^r` |
| `src/OptimalRPCholeskyWarmStart.lean` | For the original matrix recurrence, a constant-factor trace bound after a linear pivot budget implies a `1 + ε` relative trace bound within an additional `O(r/ε)` pivots |

The Lean results cover the finite lemmas and discrete trace estimates. The Gaussian and Poisson estimates, the continuous-time pivot process, and the construction of the warm start have manuscript proofs. Their formalization remains open.

The [verification log](verification.log) records a clean build of the 46 project modules with pinned external dependencies. The principal theorems include `#print axioms` checks.
