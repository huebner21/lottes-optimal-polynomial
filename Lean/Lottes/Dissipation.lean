import Lottes.Optimality
import Lottes.Cotangent
import Lottes.ImpulseSpectral
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Spectral dissipation in the energy inner product. The scaled operator
T is BA in this geometry. The approximation constant will be used only
after the spectral argument. -/
noncomputable section
namespace Lottes
open Polynomial
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : Module.End ℝ E}

theorem spectral_dissipation {k : ℕ} (hk : 1 ≤ k) (h : T.IsSymmetric)
    (hs : ∀ t : ℝ, T.HasEigenvalue t → t ∈ Set.Ioc (0:ℝ) 1) (x : E) :
    let y := aeval T (optimizer k) x
    (s k / w k ^ 2) * ⟪T y, y⟫ ≤ ‖x‖^2 - ‖y‖^2 := by
  intro y
  let n := Module.finrank ℝ E
  let hn : Module.finrank ℝ E = n := rfl
  let b := h.eigenvectorBasis hn
  have hrepr (i : Fin n) : ⟪b i, y⟫ =
      (optimizer k).eval (h.eigenvalues hn i) * ⟪b i, x⟫ := by
    rw [← b.repr_apply_apply, ← b.repr_apply_apply]
    exact spectral_coordinate h _ x i
  have ht (i : Fin n) : ⟪T y, b i⟫ = h.eigenvalues hn i * ⟪b i, y⟫ := by
    rw [h y (b i), show T (b i) = h.eigenvalues hn i • b i by
      simp [b], real_inner_smul_right, real_inner_comm y]
  rw [← b.sum_inner_mul_inner (T y) y, ← b.sum_sq_norm_inner_right x,
    ← b.sum_sq_norm_inner_right y, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [ht, hrepr, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (w_pos hk))]
  have hl : h.eigenvalues hn i ∈ Set.Ioc (0:ℝ) 1 :=
    hs _ (h.hasEigenvalue_eigenvalues hn i)
  have hh := optimizer_bound hk (Set.Ioc_subset_Icc_self hl)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ⟪b i,x⟫)]

end Lottes
