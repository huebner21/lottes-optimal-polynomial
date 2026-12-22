import Lottes.Iteration
import Lottes.Kernel
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Transfer of the scalar bounds to the energy norm

The real inner product on E is the energy inner product. The assumptions on
M = BA are precisely self-adjointness and the spectral inclusion in (0,1].
-/

noncomputable section

open Polynomial Set Finset
namespace Lottes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] {M : Module.End ℝ E} {k j : ℕ}

theorem spectral_coordinate (hM : M.IsSymmetric) (p : Polynomial ℝ)
    (v : E) (i : Fin (Module.finrank ℝ E)) :
    (hM.eigenvectorBasis rfl).repr ((aeval M p) v) i =
      p.eval (hM.eigenvalues rfl i) * (hM.eigenvectorBasis rfl).repr v i := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C_apply, map_smul, eval_C]
    rfl
  | add p q hp hq =>
    rw [map_add (aeval (R := ℝ) M), LinearMap.add_apply, map_add, eval_add, add_mul, ← hp, ← hq]
    rfl
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, Module.End.mul_apply,
      hM.eigenvectorBasis_apply_self_apply, ih]
    conv_rhs => rw [eval_mul, eval_X, mul_assoc]
    rfl

private theorem spectral_norm_sq (hM : M.IsSymmetric) (p : Polynomial ℝ) (v : E) :
    ‖(aeval M p) v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E),
      p.eval (hM.eigenvalues rfl i) ^ 2 * ((hM.eigenvectorBasis rfl).repr v i) ^ 2 := by
  rw [← (hM.eigenvectorBasis rfl).repr.norm_map ((aeval M p) v), EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectral_coordinate, mul_pow]

theorem kernel_norm_le (hk : 1 ≤ k) (hM : M.IsSymmetric)
    (hspec : ∀ x : ℝ, M.HasEigenvalue x → x ∈ Ioc (0 : ℝ) 1) (v : E) (n : ℕ) :
    ‖(aeval M (kernel k n)) v‖ ≤ ((n : ℝ) + 1) * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [spectral_norm_sq hM, mul_pow, ← (hM.eigenvectorBasis rfl).repr.norm_map v,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx : hM.eigenvalues rfl i ∈ Ioc (0 : ℝ) 1 :=
    hspec _ (hM.hasEigenvalue_eigenvalues rfl i)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he := kernel_bound hk (show hM.eigenvalues rfl i ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩) n
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) he 2)

theorem stage_norm_lt (hj : 1 ≤ j) (hjk : j ≤ k) (hM : M.IsSymmetric)
    (hspec : ∀ x : ℝ, M.HasEigenvalue x → x ∈ Ioc (0 : ℝ) 1) {v : E} (hv : v ≠ 0) :
    ‖(aeval M (stage k j)) v‖ < ‖v‖ := by
  let B := hM.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  have hc (i : Fin (Module.finrank ℝ E)) :
      (stage k j).eval (hM.eigenvalues rfl i) ^ 2 < 1 := by
    have hx : hM.eigenvalues rfl i ∈ Ioc (0 : ℝ) 1 :=
      hspec _ (hM.hasEigenvalue_eigenvalues rfl i)
    simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ (stage_contract hj hjk hx)
      (abs_nonneg _) (by decide : 2 ≠ (0 : ℕ))
  have hs : ∑ i, (B.repr v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, B.repr.norm_map]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [spectral_norm_sq hM, ← hs]
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_of_le_one_left (sq_nonneg _) (hc i).le
  · have hi : ∃ i, 0 < (B.repr v i) ^ 2 := by
      by_contra! h
      have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [hs] at hh
      exact (pow_pos (norm_pos_iff.mpr hv) 2).not_ge hh
    obtain ⟨i, hi⟩ := hi
    exact ⟨i, mem_univ i, mul_lt_of_lt_one_left hi (hc i)⟩

theorem iterate_contract (hj : 1 ≤ j) (hjk : j ≤ k) (hM : M.IsSymmetric)
    (hspec : ∀ x : ℝ, M.HasEigenvalue x → x ∈ Ioc (0 : ℝ) 1)
    (g u₀ u : E) (hu : M u = g) (hne : u₀ ≠ u) :
    ‖iterate k M g u₀ 0 j - u‖ < ‖u₀ - u‖ := by
  rw [iterate_exact M g u₀ u hu hjk]
  exact stage_norm_lt hj hjk hM hspec (sub_ne_zero.mpr hne)

end Lottes
