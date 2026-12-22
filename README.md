# An exact extremal polynomial for the multigrid V-cycle bound of Lottes

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527)

[Hexagon record](https://hexagonmath.org/2612.06031) · [Read the paper](Paper/Polynomial-smoothing.pdf) · [TeX source](Paper/main.tex) · [Lean sources and theorem map](Lean/README.md)

Section 3.3 of [Critical intervals from field moments of the Ising model](https://hexagonmath.org/2612.06063v1) connects the multigrid optimizer to a polynomial bound for magnetization. The [Lean proof of the connection](https://github.com/huebner21/ising-field-intervals/tree/d6be57c8d570f378dc601b4398b5e2a2fa5e4071/Bridge) is in the companion repository.

Theorem 1 solves the scalar optimization in [Lottes, Conjecture 3.5](https://arxiv.org/pdf/2202.08830#page=13) under the strict contractivity condition of his Lemma 3.2. The minimum is $\tan^2(\pi/(4k+2))$. The paper gives two proofs and uses the identity between the norm of the full symmetric V-cycle and the squared energy norm of its half-cycle.

Theorem 4 proves the sharp degree-independent bounds $1<\beta_1<\cdots<\beta_k<\pi/2$ for the increment weights. Corollary 5 gives a signed factorial truncation bound uniform in $k$. With $w,h$ supplied, a fixed absolute tolerance takes linear work in exact real arithmetic. There is also a classical exact linear calculation via the [radial Zernike recurrence](https://doi.org/10.1016/S0031-3203(02)00091-2) and a backward sum. Neither this bound nor the scalar optimum determines runtime or convergence on a particular hierarchy.

## Formal verification

[Lean 4.29.0 and mathlib v4.29.0](Lean/README.md) cover the numbered results, including both proofs of Theorem 1 and the V-cycle estimate under explicit energy-space hypotheses. The accompanying [dependency audit](Checks/Audit.log) and [kernel replay](Checks/Replay.log) cover the project modules. The latter checks safe declarations with the external libraries already loaded. Floating-point accuracy and the Zernike comparison are separate from these formal results.

## What the computational checks cover

The comparison uses the [PETSc v3.26.1 coefficient table](https://github.com/petsc/petsc/blob/v3.26.1/src/ksp/ksp/impls/cheby/betas.c) as data. The scripts neither compile PETSc nor execute a multigrid solve.

* **check_lottes.py** checks the trigonometric substitution by exact polynomial identities through degree 64. It compares all 136 tabulated weights for degrees 1 through 16 with a Fourier recurrence and tests 65 scalar inputs at each of those degrees. The largest observed absolute discrepancy in the table comparison was $1.1551244\cdot10^{-14}$.
* **check_recurrences.py** checks the dilation generator, its square and the second-kind impulse identities by integer arithmetic through degree 64. It also checks two perturbation patterns at the equality endpoint. The Decimal test compares 2,464 weights at each truncation order from 1 through 29 against the Fourier reconstruction, for degrees 1 through 64, 128 and 256. The test uses 96 working digits and numerical slack $10^{-70}$.
* **check_zernike.py** checks the Fourier coefficients from the radial factorial formula and the descending, fixed-degree recurrence by comparing integer coefficients of polynomials in the squared radius through degree 64. It uses no table or numerical sample.
* **Using the evaluation rule** — The generator **weight_rows(k, w, order)** in check_recurrences.py yields the approximations in Corollary 5 for successive orders. Use Decimal input $w=\sin(\pi/(4k+2))$ and guard digits, as in **check_numerical**. The first omitted term provides an analytic absolute error estimate in exact arithmetic. The Decimal tests are consistency checks and do not certify rounding error.

## Reproduction

Use Python 3.10 or later with its standard library and assertions enabled. The included logs were generated with Python 3.12.6. Run from this directory. The following commands download a single pinned data file to a fresh temporary directory. Both input identity and the numerical claims above are checked by the scripts. A mismatch stops the comparison.

~~~sh
set -eu
work=$(mktemp -d)
curl -fLsS 'https://raw.githubusercontent.com/petsc/petsc/v3.26.1/src/ksp/ksp/impls/cheby/betas.c' -o "$work/lottes-betas.c"
python3 -I -B Checks/check_zernike.py > "$work/check_zernike.log"
python3 -I -B Checks/check_recurrences.py > "$work/check_recurrences.log"
python3 -I -B Checks/check_lottes.py "$work/lottes-betas.c" > "$work/check_lottes.log"
diff -u Checks/check_zernike.log "$work/check_zernike.log"
diff -u Checks/check_recurrences.log "$work/check_recurrences.log"
diff -u Checks/check_lottes.log "$work/check_lottes.log"
~~~

The expected SHA-256 of the external input is **f785b7949a42c1630354959d281615a213be209a011054ac5f29b8cdbe435c8a**. The data are not bundled. For an offline run substitute a local copy with the same digest. Keep the scripts in the same directory. To reproduce the formal checks follow the [Lean build instructions](Lean/README.md).

The paper has an inline bibliography. With a full TeX Live installation including newpx, run the following from the repository root. Additional passes settle cross-references.

~~~sh
out=$(mktemp -d)
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" Paper/main.tex
done
~~~

The rebuilt file is main.pdf in the temporary output directory. To verify the distributed files run **shasum -a 256 -c SHA256SUMS** from the repository root. The paper contains the mathematical arguments.

## Provenance

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.

## License

The manuscript and original documentation are available under CC BY 4.0. Original code is available under Apache 2.0. See the [license terms](LICENSE.md) and [attribution notes](NOTICE.md).
