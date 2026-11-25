# A Log-Star Pivot Bound for Randomly Pivoted Cholesky

[Paper](paper/main.pdf)

## Lean proofs

- [Main pivot bound](lean/src/LogarithmicRestartMatrix.lean)
- [Single-block estimate](lean/src/LogarithmicRestartBarrier.lean)
- [Diagonal trace moment](lean/src/DiagonalTraceMoment.lean)

Install [Elan](https://github.com/leanprover/elan). On Windows, use Git Bash and an ASCII-only checkout path.

```sh
cd lean
lake exe cache get
lake build
```

[Verification log](lean/verification.log)
