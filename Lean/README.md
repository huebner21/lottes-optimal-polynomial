# An exact extremal polynomial for the multigrid V-cycle bound of Lottes

K. Hübner · [Manuscript](../Paper/Polynomial-smoothing.pdf) · Lean companion

Theorem 1 and the other numbered mathematical results have Lean proofs. The scalar result minimizes over real polynomials of degree at most $k$ with $p(0)=1$ and $|p(x)|<1$ on $(0,1]$. It applies for every $k\geq1$. For $\theta=\pi/(4k+2)$ the optimum is $\tan^2\theta$, attained uniquely by a shifted fourth-kind Chebyshev polynomial. The formal statement uses a least feasible upper bound so unbounded quotients cannot acquire a spurious finite real supremum.

## Rebuild

Use Elan and the pinned Lean and mathlib 4.29.0. Run in this directory.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean ProofPaths.lean
lake env lean --run Replay.lean
~~~

The main import is **Lottes**. **Alternation** is a local library shared verbatim with the field-moment project. The three diagnostic scripts are separate from the proof imports. [ProofPaths](ProofPaths.lean) traverses compiled project dependencies to check that the proofs share feasibility and attainment and have distinct uniqueness arguments. See its [log](../Checks/ProofPaths.log). The audit inspects dependencies of all imported project declarations including private and generated ones. Replay removes the project modules from the initial environment and replays their safe declarations with Lean's kernel. All three scripts return an error on an unexpected result.

The [dependency audit](../Checks/Audit.log) includes generated auxiliaries. Only propext, Classical.choice and Quot.sound occurred. The [kernel replay](../Checks/Replay.log) covered 597 safe declarations in 30 modules, including the umbrella import. The dependency audit counts all project declarations, including implementation artifacts, so its count differs. Neither count is a count of mathematical results.

## Where to review the claims

| Paper | Names and files | What the proof checks |
|---|---|---|
| Theorem 1, interpolation | [Optimality](Lottes/Optimality.lean), **Lottes.theorem_one** | Least cost, existence of a maximum for the optimizer and the equality case. [Optimizer](Lottes/Optimizer.lean) proves the polynomial formula. [Alternation](Alternation.lean) supplies the signed interpolation argument. |
| Theorem 1, separation | [Riesz](Lottes/Riesz.lean), **Lottes.Riesz.theorem_one** | The transformed polynomial is bounded on the entire circle. Extremal zero separation implies rigidity. [RieszTrig](Lottes/RieszTrig.lean) and [RieszSeparation](Lottes/RieszSeparation.lean) prove the separation argument used here. Both routes use the common polynomial machinery. The second avoids the first proof’s derivative comparison. |
| Corollary 2 | [VCycle](Lottes/VCycle.lean), **symmetric_vcycle**, and [Conjecture](Lottes/Conjecture.lean), **conjecture_3_5** | Prolongation is an isometry in the energy metric. The fine-to-coarse error operator is $H=E^\dagger$. The norm of $H^\dagger H$ equals $\Vert H\Vert^2$. Both upper bounds are maxima over the same list of level constants and degrees. The coarsest solve is exact. |
| Inverse loss | [Cotangent](Lottes/Cotangent.lean) and [Asymptotic](Lottes/Asymptotic.lean) | The strict cotangent comparison uses differentiation. The remainder after the three displayed terms is positive and at most $2/(45k^4)$. |
| Section 2 | [Recurrence](Lottes/Recurrence.lean), [Iteration](Lottes/Iteration.lean) | Contractivity of each nonconstant stage, the vector recurrence, and agreement of the final error with evaluation of the optimizer at the scaled operator. |
| Proposition 3 | [Perturbation](Lottes/Perturbation.lean), **perturbation_bound**, **perturbation_attained**, **amplification_growth** | The propagated perturbation bound and equality for every prescribed nonnegative profile when eigenvalue one occurs. For unit perturbations the sharp envelope over the allowed matrices lies between $(k+1)(k+2)/6$ and $k(k+1)/2$. |
| Theorem 4 | [Weights](Lottes/Weights.lean) and [Fourier](Lottes/Fourier.lean) | The increment representation, Fourier recovery, strict order in a row, extreme values and their limits. The last weight also increases strictly with degree. The index-zero auxiliary weight is 1. |
| Corollary 5 | [WeightBounds](Lottes/WeightBounds.lean), [WeightSweep](Lottes/WeightSweep.lean), [Work](Lottes/Work.lean) | The signed factorial error and list algorithm agree for all $k,R$. Counting scalar arithmetic as described in Work, the charge is at most $19k(R+1)$ for $k\geq1$. With $R=18$ the exact-real error is less than $8.23\cdot10^{-18}$. |
| Controls | [Controls](Lottes/Controls.lean) | Exact degree-one and degree-two polynomials, losses and weights, including $\beta_{1,1}=9/8$ and $\tan^2(\pi/10)=1-2/\sqrt5$. |

## Boundaries of the formal result

The energy-space formulation takes the assumptions of a valid hierarchy explicitly. See **Level**, **down** and **Cycle**. These include symmetry, spectral normalization, the Galerkin isometry and the approximation inequality. The proof derives the recursive V-cycle estimate from those assumptions. An application must still check them for its matrices. The word “optimal” concerns the scalar extremal problem.

The computation proof uses real arithmetic with $w,h$ supplied. It controls truncation error and lengths of the lists in the sweeps. The operation count uses the stated cost model. The storage statement in the paper uses the lengths proved here and reuse of a bounded number of arrays. The implementation’s peak memory, rounding error, timing, historical priority, and the Python experiments are outside these theorems. So are the contextual Zernike identification, the reciprocal-approximation remark and the illustrative $BA=I/2$ estimate for a fixed matrix. The sharp envelope in Proposition 3 does not require every fixed matrix to attain it.

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, implement and revise these Lean files, and run internal checks. Independent mathematical review remains important.
