# Lean proofs for randomly pivoted Cholesky

Run these commands in this directory with Lean 4.19.0 and Lake. The manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
```

The main entry point is [original_rpcholesky_of_clock_bound](src/OptimalRPCholeskyExceptional.lean). It proves the expected trace bound after `min(n, m + s)` pivots for a real or complex positive semidefinite matrix, assuming `m ≥ 2r`, `B ≥ 1`, `ε > 0`, `s ≥ (B + 1)r/ε` and the probability bound below.

**Remaining hypothesis.** For every input of unit rank-r tail trace, the probability that the residual trace exceeds B after m pivots is at most `2 exp(-7r)`. This is `UnitClockBound` in Lean and equation (3.1) in the [paper](../paper/main.pdf). Sections 2 and 3 give the probabilistic proof. The Gaussian and Poisson estimates and the continuous-time argument have not been formalized.

| Paper | Lean source |
| --- | --- |
| Section 2, finite overlap and counting inequalities | [Scalar estimates](src/DoubleProjectionWindowScalar.lean) and [finite sums](src/DoubleProjectionFinite.lean) |
| Section 4, trace moment after 2r pivots | [Cold moment](src/OptimalRPCholeskyColdMoment.lean) |
| Equations (4.1) and (4.2), scaling, zero tail and dimension cap | [Exceptional paths](src/OptimalRPCholeskyExceptional.lean) |
| Relative error after a constant-factor estimate | [Trace recurrence](src/OptimalRPCholeskyWarmStart.lean) |

The [verification log](verification.log) records a clean compilation of 47 project modules with prebuilt dependencies, axiom reports and source hashes.
