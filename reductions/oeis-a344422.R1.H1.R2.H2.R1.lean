import OMAReductions.R_oeis_a344422_R1_H1_R2
import Mathlib

-- Reduction oeis-a344422.R1.H1.R2.H2.R1 of step oeis-a344422.R1.H1.R2.H2
-- Credit: @neurofoo
-- Source: https://oeis.org/A344422
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402912 (via LTS Wiki)
-- Uses the parent's decimal identities, base layer and support estimate.
-- Adapts its cube coprimality argument and logarithmic blocks.

/-!
Consider strings of eights of lengths 2^a 3^b 5^c. At each doubling of
the length, the parent gets b+1 divisor factors of two for c=0. Here
each additional power of five gives another b+1. The key is that
Φ10(x^3) = Φ10(x) Φ30(x) is a coprime splitting at decimal powers.
We prove the needed identities directly over the naturals.

For a record m with r distinct prime factors, t = log₃₀(log₁₀ m)
(integer logs) now satisfies t² ≤ 5r. This leaves only odd candidates
passing the old tests, this support test and the full three-parameter
family of divisor thresholds. The last comparison remains open.
-/

namespace OMA.R_oeis_a344422_R1_H1_R2_H2_R1

open OMA.S_oeis_a344422
open OMA.R_oeis_a344422_R1_H1_R2
  (two_divisors plus_factors eights_pal double_step support_upper)

/-- Independent construction of even competitors. -/
def H1 : Prop :=
  ∀ a b c : ℕ, ∃ k : ℕ, IsPal k ∧ Even k ∧ k < 10^(2^a * 3^b * 5^c) ∧
    2^(2 + a*((b+1)*(c+1))) ≤ k.divisors.card

/-- The old candidate list with a quadratic support test and all c layers. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → IsPal m → Odd m →
    m < 10^(6^(3*m.primeFactors.card+1)) →
    (Nat.log 30 (Nat.log 10 m))^2 ≤ 5*m.primeFactors.card →
    (∀ a b c : ℕ, 10^(2^a * 3^b * 5^c) ≤ m →
      2^(2 + a*((b+1)*(c+1))) < m.divisors.card) →
    ∃ k < m, IsPal k ∧ m.divisors.card ≤ k.divisors.card

lemma cube_id (x : ℕ) (hx : 2 ≤ x) :
    x^3+1 = (x+1)*(3+(x+1)*(x-2)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  ring

lemma five_id (x : ℕ) (hx : 2 ≤ x) :
    x^5+1 = (x+1)*(5+(x+1)*(2+(x-2)*(x^2+3))) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  ring

/- The new factor is Φ30(x), written as a positive polynomial at x=2+t.
    Its product with Φ6(x) is Φ6(x^5). -/
set_option maxHeartbeats 600000 in
lemma new_factor (x : ℕ) (hx : 2 ≤ x) :
    ∃ v : ℕ, 1 < v ∧
      (x^5)^3+1 = (x^5+1)*((3+(x+1)*(x-2))*v) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  refine ⟨1+(2+t)+(2+t)^3*(t^5+11*t^4+48*t^3+103*t^2+107*t+41), by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]
  ring

lemma grow_layer (x u : ℕ) (hx : 2 ≤ x) (h3 : x % 3 = 1)
    (hu : x^5+1 = (x+1)*u) :
    ∃ w : ℕ, (x^3)^5+1 = (x^3+1)*w ∧ u.divisors.card*2 ≤ w.divisors.card := by
  obtain ⟨v,hv,he⟩ := new_factor x hx
  have hx5 : 2 ≤ x^5 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 1 ≤ 5)
    rw [pow_one] at h
    exact hx.trans h
  have eq : (3+(x+1)*(x-2))*v = 3+(x^5+1)*(x^5-2) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x^5+1)
      (he.symm.trans (cube_id (x^5) hx5))
  have cop : Nat.Coprime (x^5+1) ((3+(x+1)*(x-2))*v) := by
    rw [eq,Nat.coprime_add_mul_left_right]
    have hm : x^5 % 3 = 1 := by rw [Nat.pow_mod, h3]; norm_num
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [hu,Nat.coprime_mul_iff_left] at cop
  have factors := cop.2.symm
  rw [Nat.coprime_mul_iff_left] at factors
  have huv : Nat.Coprime u v := factors.2.symm
  refine ⟨u*v, ?_, ?_⟩
  · rw [show (x^3)^5 = (x^5)^3 by ring, he, hu, cube_id x hx]
    ring
  · rw [huv.card_divisors_mul]
    exact Nat.mul_le_mul_left _ (two_divisors v hv)

lemma layer (d b : ℕ) (hd : 0 < d) :
    ∃ u : ℕ, (10^(d*3^b))^5+1 = (10^(d*3^b)+1)*u ∧ 2^(b+1) ≤ u.divisors.card := by
  induction b with
  | zero =>
    rw [pow_zero,mul_one]
    have hx : 1 < (10:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
    exact ⟨_, five_id _ hx, two_divisors _ (by omega)⟩
  | succ b ih =>
    obtain ⟨u,he,hl⟩ := ih
    have hx : 1 < (10:ℕ)^(d*3^b) := one_lt_pow₀ (by decide) (by positivity)
    have hm : 10^(d*3^b) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    obtain ⟨w,hw,g⟩ := grow_layer _ u hx hm he
    rw [pow_succ 3, ← mul_assoc, pow_mul 10, pow_succ 2 (b+1)]
    exact ⟨w,hw,(Nat.mul_le_mul_right 2 hl).trans g⟩

lemma plus_grid (d b c : ℕ) (hd : 0 < d) :
    2^((b+1)*(c+1)) ≤ (10^(d*3^b*5^c)+1 : ℕ).divisors.card := by
  induction c with
  | zero => simpa using plus_factors d b hd
  | succ c ih =>
    let e := d*5^c
    have he : 0 < e := by unfold e; positivity
    have rearr : d*3^b*5^c = e*3^b := by unfold e; ring
    rw [rearr] at ih
    obtain ⟨u,hu,hl⟩ := layer e b he
    let x := 10^(e*3^b)
    have hx : 1 < x := one_lt_pow₀ (by decide : 1 < (10:ℕ)) (by positivity)
    have eq : u = 5+(x+1)*(2+(x-2)*(x^2+3)) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x+1)
        (hu.symm.trans (five_id x hx))
    have cop : Nat.Coprime (x+1) u := by
      rw [eq,Nat.coprime_add_mul_left_right]
      have h5 : 5 ∣ x := dvd_pow (by decide : 5 ∣ 10) (by positivity : e*3^b ≠ 0)
      exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega)).symm
    rw [pow_succ 5, ← mul_assoc, rearr, pow_mul 10 (e*3^b) 5, hu,
      show (b+1)*(c+1+1) = (b+1)*(c+1)+(b+1) by ring, pow_add]
    change _ ≤ ((x+1)*u).divisors.card
    rw [cop.card_divisors_mul]
    exact Nat.mul_le_mul ih hl

theorem grid (a b c : ℕ) :
    2^(2 + a*((b+1)*(c+1))) ≤
      (Nat.ofDigits 10 (List.replicate (2^a*3^b*5^c) (8:ℕ))).divisors.card := by
  induction a with
  | zero =>
    rw [zero_mul,add_zero]
    obtain ⟨hp,h8,_⟩ := eights_pal (2^0*3^b*5^c) (by positivity)
    have hbase : 2^2 ≤ (8:ℕ).divisors.card := by decide
    exact hbase.trans (Finset.card_le_card (Nat.divisors_subset_of_dvd hp.1.ne' h8))
  | succ a ih =>
    rw [show 2^(a+1)*3^b*5^c = 2^a*3^b*5^c*2 by ring,
      double_step _ (by positivity),
      show 2+(a+1)*((b+1)*(c+1)) = (2+a*((b+1)*(c+1)))+((b+1)*(c+1)) by ring,
      pow_add]
    exact Nat.mul_le_mul ih (plus_grid (2^a) b c (by positivity))

theorem competitors5 : H1 := by
  intro a b c
  obtain ⟨hp,h8,hl⟩ := eights_pal (2^a*3^b*5^c) (by positivity)
  exact ⟨_,hp,even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) h8),hl,grid a b c⟩

/-- This estimate applies to all record palindromes, independently of parity. -/
theorem support5 (h : H1) {m : ℕ} (hm : IsTerm m) :
    (Nat.log 30 (Nat.log 10 m))^2 ≤ 5*m.primeFactors.card := by
  let d := Nat.log 10 m
  let t := Nat.log 30 d
  change t^2 ≤ 5*m.primeFactors.card
  by_cases hd : d = 0
  · simp [t, hd]
  have hlo : 10^(2^t*3^t*5^t) ≤ m := by
    rw [← mul_pow, ← mul_pow]
    exact (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.pow_log_le_self 30 hd)).trans
      (Nat.pow_log_le_self 10 hm.1.1.ne')
  have hhi : m < 10^(30^(t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 10) m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.lt_pow_succ_log_self (by decide : 1 < 30) d))
  obtain ⟨k,hk,_,hl,hkdiv⟩ := h t t t
  have low := hkdiv.trans_lt (hm.2 k (hl.trans_le hlo) hk)
  have hex : 4 * 30^(t+1) ≤ 2^(5*t+7) := calc
    _ ≤ 4 * (2^5)^(t+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by
      rw [← pow_mul, show 5*t+7 = 2+5*(t+1) by ring, pow_add]
      norm_num
  have gap := low.trans_le ((support_upper hm.1.1 hhi).trans
    (Nat.pow_le_pow_left hex m.primeFactors.card))
  rw [← pow_mul, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at gap
  by_contra! bad
  have contra := Nat.mul_le_mul_left (5*t+7) bad.le
  linarith only [gap, contra, Nat.zero_le t, Nat.zero_le (t^2)]

theorem record_support {m : ℕ} (hm : IsTerm m) :
    (Nat.log 30 (Nat.log 10 m))^2 ≤ 5*m.primeFactors.card :=
  support5 competitors5 hm

theorem main : H1 → H2 → OMA.R_oeis_a344422_R1_H1_R2.H2 := by
  intro h1 h2 m hm hp ho hsize _
  by_contra! hbad
  have recM : IsTerm m := ⟨hp, fun k hk hpal => hbad k hk hpal⟩
  have bounds (a b c : ℕ) (hle : 10^(2^a*3^b*5^c) ≤ m) :
      2^(2+a*((b+1)*(c+1))) < m.divisors.card := by
    obtain ⟨k,hk,_,hl,hd⟩ := h1 a b c
    exact hd.trans_lt (recM.2 k (hl.trans_le hle) hk)
  obtain ⟨k,hk,hpal,hdiv⟩ := h2 m hm hp ho hsize (support5 h1 recM) bounds
  exact hdiv.not_gt (recM.2 k hk hpal)

end OMA.R_oeis_a344422_R1_H1_R2_H2_R1
