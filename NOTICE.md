# Attribution and dependencies

An exact extremal polynomial for the multigrid V-cycle bound of Lottes  
Copyright 2026 K. Hübner

The original Lean project uses [Lean](https://github.com/leanprover/lean4) and [mathlib](https://github.com/leanprover-community/mathlib4). The toolchain and dependency revisions are recorded in [lean-toolchain](Lean/lean-toolchain) and [lake-manifest.json](Lean/lake-manifest.json). The dependencies are installed separately and retain their own licenses.

The numerical comparison reads the [PETSc v3.26.1 coefficient table](https://github.com/petsc/petsc/blob/v3.26.1/src/ksp/ksp/impls/cheby/betas.c) supplied by the person running the check. The repository includes no copy of that file. The paper cites the original multigrid, approximation and optics sources. Its authorship and AI disclosure appear in Section 4.
