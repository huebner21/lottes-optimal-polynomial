import Mathlib.Tactic.LinearCombination
import Lottes.WeightCore
import Lottes.Optimizer

/-! # The shifted Chebyshev basis diagonalizes dilation in monomial coordinates -/
noncomputable section
namespace Lottes.Weight
open Finset Polynomial

/-- Translating the origin to t = -1 makes the generator X d/dX. -/
def P (n : ℕ) : ℝ[X] := (W n).comp (X - 1)

theorem P_rec (n : ℕ) : P (n+2) = 2 * (X-1) * P (n+1) - P n := by
  simp [P, W, mul_comp, sub_comp]

def S (n : ℕ) : ℝ[X] := ∑ i ∈ range n, C (d i) * P i

theorem S_succ (n : ℕ) :
    S (n+1) = S n + (2 * (n : ℝ[X]) + 1) * P n := by
  simp [S, sum_range_succ, d, map_ofNat]

theorem S_aux (n : ℕ) :
    2 * (X - 2) * S (n+1) =
    (2 * (n : ℝ[X]) + 1) * P (n+1) - (2 * (n : ℝ[X]) + 3) * P n := by
  induction n with
  | zero =>
    simp [S, d, P, W, mul_comp, add_comp]
    ring
  | succ n ih =>
    rw [S_succ (n+1), P_rec]
    push_cast
    linear_combination ih

theorem generator (n : ℕ) :
    X * derivative (P n) = (n : ℝ[X]) * P n + S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P, W, S]
  | one =>
    simp [P, W, S, d, mul_comp, add_comp]
    ring
  | more n h0 h1 =>
    have H := S_aux n
    rw [P_rec, map_sub, derivative_mul, derivative_mul]
    simp only [map_sub, derivative_X, derivative_one, derivative_ofNat]
    rw [S_succ (n+1)]
    rw [S_succ n] at H h1 ⊢
    push_cast at *
    linear_combination 2 * (X - 1) * h1 - h0 + H

theorem gen_coeff (j n : ℕ) :
    (n : ℝ) * (P j).coeff n = j * (P j).coeff n +
      ∑ i ∈ range j, d i * (P i).coeff n := by
  have H := congrArg (fun p : ℝ[X] => p.coeff n) (generator j)
  have he : (X * derivative (P j)).coeff n = (n : ℝ) * (P j).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  dsimp only at H
  rw [he, coeff_add, ← map_natCast (C : ℝ →+* ℝ[X]) j, coeff_C_mul, S, finset_sum_coeff] at H
  simp only [coeff_C_mul] at H
  exact H

theorem applyM_dual (k n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range (k+1), applyM k u i * (P i).coeff n) =
    (n : ℝ) * ∑ i ∈ range (k+1), u i * (P i).coeff n := by
  simp_rw [applyM, add_mul, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm (s := range (k+1)) (t := range (k+1)), ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have ht : (∑ i ∈ range (k+1),
        d i * (if i < j then u j else 0) * (P i).coeff n) =
      u j * ∑ i ∈ range j, d i * (P i).coeff n := by
    have hset : (range (k+1)).filter (· < j) = range j := by
      ext i
      simp only [mem_filter, mem_range]
      have h := mem_range.mp hj
      omega
    rw [mul_sum]
    conv_rhs => rw [← hset, sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> ring
  rw [ht, ← mul_assoc, mul_comm (n : ℝ), mul_assoc (u j) (n : ℝ), gen_coeff]
  ring

end Lottes.Weight
