import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The triangular operator and its signed exponential series
We store a column by its entries at natural numbers 0 through k.
The upper triangle acts through suffix sums.
-/

noncomputable section
namespace Lottes.Weight
open Finset Filter Topology

def d (i : ℕ) : ℝ := 2 * (i : ℝ) + 1

theorem d_pos (i : ℕ) : 0 < d i := by unfold d; positivity

/-- Matrix product via the running sum of entries to the right of i. -/
def applyM (k : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  i * v i + d i * ∑ j ∈ range (k+1), if i < j then v j else 0

def col (k : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = k then 1 else 0
  | r+1 => applyM k (col k r)

variable {k i j : ℕ}

theorem applyM_scale (k : ℕ) (a : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    applyM k (fun j => a * v j) i = a * applyM k v i := by
  have ha : ∀ j, (if i < j then a * v j else 0) = a * (if i < j then v j else 0) := by
    intro j; split <;> simp
  simp_rw [applyM, ha, ← mul_sum]
  ring

theorem applyM_mono {u v : ℕ → ℝ} (h : ∀ i ≤ k, u i ≤ v i) (hi : i ≤ k) :
    applyM k u i ≤ applyM k v i := by
  have hd := (d_pos i).le
  apply add_le_add (mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg i))
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hd
  intro j hj
  split
  · exact h j (Nat.le_of_lt_succ (mem_range.mp hj))
  · exact le_rfl

theorem col_nonneg (k r i : ℕ) : 0 ≤ col k r i := by
  induction r generalizing i with
  | zero => by_cases hi : i = k <;> simp [col, hi]
  | succ r ih =>
    rw [col, applyM]
    apply add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _))
    apply mul_nonneg (d_pos _).le
    apply sum_nonneg
    intro j _
    split <;> simp [ih]

theorem col_top (k r : ℕ) : col k r k = (k : ℝ)^r := by
  induction r with
  | zero => simp [col]
  | succ r ih =>
    have hz : (∑ j ∈ range (k+1), if k < j then col k r j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact if_neg (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [col, applyM, hz, ih, pow_succ']; ring

theorem col_one (hi : i < k) : col k 1 i = d i := by
  rw [col, applyM, col]
  rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
  · simp [hi, hi.ne]
  · intro j _ hj
    simp [hj]

theorem sum_d (k : ℕ) : ∑ i ∈ range k, d i = (k : ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, d]
    push_cast; ring

theorem sum_d_sq (k : ℕ) :
    ∑ i ∈ range k, d i ^ 2 = (k : ℝ) * (4 * (k : ℝ)^2 - 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, d]
    push_cast; ring

def K (k : ℕ) : ℝ := (k : ℝ) * (k + 1)

theorem col_two_le (hi : i ≤ k) : col k 2 i ≤ K k * col k 1 i := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [col_top, col_top, K]
    have hk : 0 ≤ (i : ℝ) := by positivity
    nlinarith [pow_nonneg hk 3]
  have hsum : ∑ j ∈ range (k+1), col k 1 j = K k := by
    rw [sum_range_succ, col_top, sum_congr rfl (g := d) (fun j hj => col_one (mem_range.mp hj)),
        sum_d, K]
    ring
  have hu : (i : ℝ) + (∑ j ∈ range (k+1), if i < j then col k 1 j else 0) ≤ K k := by
    rw [← hsum]
    have H := sum_le_sum (s := range (k+1))
      (f := fun j => (if j = i then (i : ℝ) else 0) + (if i < j then col k 1 j else 0))
      (g := col k 1) (by
        intro j _
        by_cases he : j = i
        · subst j; simp [col_one hi, d]; linarith
        · simp only [if_neg he, zero_add]
          split
          · exact le_rfl
          · exact col_nonneg _ _ _)
    rw [sum_add_distrib, sum_ite_eq' _ i, if_pos (mem_range.mpr (by omega))] at H
    exact H
  rw [col, applyM, col_one hi]
  nlinarith [mul_le_mul_of_nonneg_left hu (d_pos i).le]

theorem col_succ_le (hi : i ≤ k) (r : ℕ) :
    col k (r+2) i ≤ K k * col k (r+1) i := by
  induction r generalizing i with
  | zero => exact col_two_le hi
  | succ r ih =>
    change applyM k (col k (r+2)) i ≤ K k * applyM k (col k (r+1)) i
    rw [← applyM_scale]
    exact applyM_mono (fun j hj => ih hj) hi

end Lottes.Weight
