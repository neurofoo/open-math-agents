import OMAReductions.R_oeis_a357961_R1_H2_R2_H1_R1
import Mathlib

-- Step oeis-a357961.R1.H2.R2.H1.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A357961
-- Strengthens the jump argument and uses the potential from @Zihanbubu.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403083
-- The displacement estimate motivating the hypothesis is due to @flash631.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390064

namespace Endpoint357961
open Real

lemma binary_bound (k : ℕ) : k^2 + 1 ≤ 2^k + k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases small : k < 3
    · interval_cases k <;> decide
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left k (show 3 ≤ k by omega)]

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log y - log x)*x ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have hh := (le_div_iff₀ hx).mp (le_sub_iff_add_le.mp h)
  linarith only [hh]

/-- Using two tangents, one at x and the other at x+1, avoids the
    stronger and occasionally false requirement k² ≤ x. -/
lemma split_bound (x y k : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hk : 0 ≤ k) (le : k ≤ x) (jump : y ≤ x+k) (sq : k^2+1 ≤ x+k) :
    (log y - log x)*y ≤ k+1 := by
  have hx1 : 0 < x+1 := by positivity
  have a := tangent hx hx1
  have b := tangent hx1 hy
  have c : (log y - log x)*(x*(x+1)) ≤ k*x+1 := by
    linarith only [mul_le_mul_of_nonneg_right a hx1.le,
      mul_le_mul_of_nonneg_right b hx.le, mul_le_mul_of_nonneg_right jump hx.le]
  have cost : (k*x+1)*(x+k) ≤ (k+1)*(x*(x+1)) := by
    linarith only [mul_le_mul_of_nonneg_right sq hx.le, le]
  apply le_of_mul_le_mul_right _ (mul_pos hx hx1)
  rw [mul_right_comm (log y - log x) y]
  exact (mul_le_mul_of_nonneg_right c hy.le).trans
    ((mul_le_mul_of_nonneg_left jump (by positivity : 0 ≤ k*x+1)).trans cost)

/-- Every logarithmic upward jump can be charged at unit weight
    at its endpoint, including the jump from 8 to 11. -/
theorem unit_cost (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ x + Nat.log 2 x) :
    log 2 * log (log 2 + log y) ≤ log 2 * log (log 2 + log x) + 1/(y:ℝ) := by
  have X : 0 < (x:ℝ) := by exact_mod_cast hx
  have Y : 0 < (y:ℝ) := by exact_mod_cast (hx.trans hxy)
  have L : 0 < log 2 := log_pos (by norm_num)
  have A : 0 < log 2 + log x := add_pos_of_pos_of_nonneg L
    (log_nonneg (by exact_mod_cast hx))
  have B : 0 < log 2 + log y := add_pos_of_pos_of_nonneg L
    (log_nonneg (by exact_mod_cast hx.trans hxy))
  have base := Nat.pow_log_le_self 2 hx.ne'
  have lower : (Nat.log 2 x:ℝ)*log 2 ≤ log x := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast base
  have sq : (Nat.log 2 x)^2+1 ≤ x + Nat.log 2 x := by
    have hs := binary_bound (Nat.log 2 x)
    omega
  have inner := split_bound x y (Nat.log 2 x) X Y (by positivity)
    (by exact_mod_cast Nat.log_le_self 2 x) (by exact_mod_cast hy) (by exact_mod_cast sq)
  have outer := mul_le_mul_of_nonneg_right (tangent A B) Y.le
  have paid : (log (log 2 + log y) - log (log 2 + log x)) * y *
      (log 2 + log x) ≤ (Nat.log 2 x:ℝ)+1 := by
    linarith only [outer, inner]
  have unit : log 2 * (log (log 2 + log y) - log (log 2 + log x)) ≤ 1/(y:ℝ) := by
    rw [le_div_iff₀ Y]
    apply le_of_mul_le_mul_right _ A
    linarith only [mul_le_mul_of_nonneg_left paid L.le, lower]
  linarith only [unit]

end Endpoint357961

theorem OMA.solution : OMA.R_oeis_a357961_R1_H2_R2_H1_R1.H1 := by
  intro x y hx hxy hy
  exact (Endpoint357961.unit_cost x y hx hxy hy).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity)))
