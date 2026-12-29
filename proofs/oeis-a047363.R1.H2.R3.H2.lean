import OMAReductions.R_oeis_a047363_R1_H2_R3
import Mathlib

-- Step oeis-a047363.R1.H2.R3.H2
-- Credit: @neurofoo
-- Source: https://oeis.org/A047363
-- The parent proves spacing at scale X. We use its area_identity and
-- area_bounds, adapting its integer reduction and square counting argument.
-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402729
-- Earlier short-interval counting argument by @kumagi.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea7571e907338703159cf4c458d34aef68f8213f/reductions/oeis-a047363.R1.H2.R1.lean

namespace CubicSpacing047363

open Finset OMA.R_oeis_a047363_R1_H2_R3

/-- Modulo two, differences of ordinates equal differences of abscissae. -/
private lemma parity {u v a b : ℤ} (h : v^2 + a^3 = u^2 + b^3) :
    (v : ZMod 2) - u = (b : ZMod 2) - a := by
  have sq2 : ∀ z : ZMod 2, z^2 = z := by decide
  have cu2 : ∀ z : ZMod 2, z^3 = z := by decide
  have e : ((v^2 + a^3 : ℤ) : ZMod 2) = ((u^2 + b^3 : ℤ) : ZMod 2) :=
    congrArg (fun z : ℤ => (z : ZMod 2)) h
  push_cast at e
  simp only [sq2, cu2] at e
  linear_combination e

private lemma area_min {a b c u v w : ℤ}
    (h₁ : v^2 + a^3 = u^2 + b^3) (h₂ : w^2 + a^3 = u^2 + c^3)
    (h : 0 < (b-a)*(w-u) - (c-a)*(v-u)) :
    2 ≤ (b-a)*(w-u) - (c-a)*(v-u) := by
  have he : (((b-a)*(w-u) - (c-a)*(v-u) : ℤ) : ZMod 2) = 0 := by
    push_cast
    rw [parity h₁, parity h₂]
    ring
  by_contra! hs
  have ho : (b-a)*(w-u) - (c-a)*(v-u) = 1 := by omega
  rw [ho, Int.cast_one] at he
  exact one_ne_zero he

private lemma quad_min {X a b : ℤ} (ha : 16*X^6 ≤ a) (hb : a ≤ b) :
    768*X^12 ≤ a^2 + a*b + b^2 := by
  have h := ha.trans hb
  have : 0 ≤ a := le_trans (by positivity) ha
  calc
    _ = (16*X^6)^2 + (16*X^6)*(16*X^6) + (16*X^6)^2 := by ring
    _ ≤ _ := by gcongr

/-- Keep the product subtracted in the area formula. -/
private lemma area_upper {X a b c u v w : ℤ}
    (ha : 16*X^6 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 17*X^6)
    (hu : 63*X^9 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ 71*X^9)
    (hx : 0 < X) :
    (a+b+c)*(v+u)*(w+v) - (a^2+a*b+b^2)*(b^2+b*c+c^2) ≤ 438540*X^24 := by
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb₀ := ha₀.trans hab
  have hc₀ := hb₀.trans hbc
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hv₀ := hu₀.trans_le huv
  have hw₀ := hv₀.trans_le hvw
  have h₁ : a+b+c ≤ 51*X^6 := by omega
  have h₂ : v+u ≤ 142*X^9 := by omega
  have h₃ : w+v ≤ 142*X^9 := by omega
  calc
    _ ≤ (51*X^6)*(142*X^9)*(142*X^9) - (768*X^12)*(768*X^12) := by
      apply sub_le_sub
      · gcongr
      · exact mul_le_mul (quad_min ha hab.le) (quad_min (ha.trans hab.le) hbc.le)
          (by positivity) (by positivity)
    _ = _ := by ring

/-- The two adjacent gaps sum to the span. -/
private lemma gap_bound {a b c X : ℤ} (ha : a < b) (hb : b < c)
    (hs : c ≤ 3*X + a) : 4 * ((b-a)*(c-a)*(c-b)) ≤ 27*X^3 := by
  have quad : 4*(b-a)*(c-b) ≤ (c-a)^2 := by
    nlinarith only [sq_nonneg ((b-a)-(c-b))]
  calc
    _ = 4*(b-a)*(c-b)*(c-a) := by ring
    _ ≤ (c-a)^2 * (c-a) := mul_le_mul_of_nonneg_right quad (by omega)
    _ = (c-a)^3 := by ring
    _ ≤ (3*X)^3 := by gcongr <;> omega
    _ = _ := by ring

lemma triple_int {X a b c u v w : ℤ}
    (hx : 0 < X) (ha : 16*X^6 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 17*X^6)
    (hu : 63*X^9 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ 71*X^9)
    (h₁ : v^2 + a^3 = u^2 + b^3) (h₂ : w^2 + a^3 = u^2 + c^3) :
    3*X + a < c := by
  obtain ⟨hpos,_,hden⟩ := area_bounds hx ha hab hbc hc hu huv hvw hw
  let D := (b-a)*(w-u) - (c-a)*(v-u)
  let M := (w+u)*(v+u)*(w+v)
  have he : D * M = _ := area_identity h₁ h₂
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hden
  have hba : 0 < b-a := by omega
  have hca : 0 < c-a := by omega
  have hcb : 0 < c-b := by omega
  have hD : 0 < D := by
    apply pos_of_mul_pos_left _ hM.le
    rw [he]
    exact mul_pos (by positivity) hpos
  have hd : 2 ≤ D := area_min h₁ h₂ hD
  have hup := area_upper ha hab hbc hc hu huv hvw hw hx
  by_contra! hs
  have hsmall : 4 * (D*M) < 8 * M := by
    rw [he, ← mul_assoc]
    calc
      _ ≤ (27*X^3) * (438540*X^24) :=
        mul_le_mul (gap_bound hab hbc hs) hup hpos.le (by positivity)
      _ = 11840580*X^27 := by ring
      _ < 16003008*X^27 := mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 8 * (2000376*X^27) := by ring
      _ ≤ 8 * M := mul_le_mul_of_nonneg_left hden (by decide)
  have hlarge := mul_le_mul_of_nonneg_right hd hM.le
  omega

lemma triple :
    ∀ X a b c u v w : ℕ, 0 < X → 16*X^6 ≤ a → a < b → b < c → c ≤ 17*X^6 →
    63*X^9 ≤ u → u ≤ v → v ≤ w → w ≤ 71*X^9 →
    v^2 + a^3 = u^2 + b^3 → w^2 + a^3 = u^2 + c^3 → 3*X < c - a := by
  intro X a b c u v w hx ha hab hbc hc hu huv hvw hw h₁ h₂
  have h := triple_int (X := (X : ℤ)) (a := a) (b := b) (c := c)
    (u := u) (v := v) (w := w) (by exact_mod_cast hx) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hc)
    (by exact_mod_cast hu) (by exact_mod_cast huv) (by exact_mod_cast hvw)
    (by exact_mod_cast hw) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  omega

/-- Each group of three consecutive bins from the parent proof costs
at most two squares in total. -/
lemma count_squares_three {X : ℕ} (hx : 0 < X) (s : Finset ℕ)
    (f : ℕ → ℕ)
    (hs : ∀ i ∈ s, 16*X^6 ≤ i ∧ i < 17*X^6)
    (hb : ∀ i ∈ s, 4095*X^18 ≤ f i ∧ f i ≤ 4914*X^18)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f j + i^3 = f i + j^3)
    (sq : ∀ i ∈ s, ∃ u : ℕ, f i = u^2) :
    s.card ≤ 2*((X^5+2)/3) := by
  choose! r hr using sq
  have hroot (i : ℕ) (hi : i ∈ s) : 63*X^9 ≤ r i ∧ r i ≤ 71*X^9 := by
    obtain ⟨h1,h2⟩ := hb i hi
    rw [hr i hi] at h1 h2
    constructor <;> apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp <;>
      rw [mul_pow, ← pow_mul] <;> norm_num <;> omega
  have mono (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb' : b ∈ s) (h : a < b) : r a ≤ r b := by
    have hf := hd a ha b hb'
    rw [hr a ha, hr b hb'] at hf
    have := Nat.pow_le_pow_left h.le 3
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    omega
  let t := range ((X^5+2)/3)
  have bounds (i : ℕ) (hi : i ∈ s) : 16*X^5 ≤ i/X ∧ i/X < 17*X^5 := by
    obtain ⟨hl,hu⟩ := hs i hi
    rw [pow_succ X 5, ← Nat.mul_assoc] at hl hu
    exact ⟨(Nat.le_div_iff_mul_le hx).mpr hl, (Nat.div_lt_iff_lt_mul hx).mpr hu⟩
  have hm : Set.MapsTo (fun i => (i/X - 16*X^5)/3) ↑s ↑t := by
    intro i hi
    have := bounds i hi
    apply mem_range.mpr
    change (i/X - 16*X^5)/3 < (X^5+2)/3
    omega
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _j ∈ t, 2 := by
      apply sum_le_sum
      intro k _
      apply short_interval_card
      intro a ha b hb' c hc hab hbc
      obtain ⟨ha,hka⟩ := mem_filter.mp ha
      obtain ⟨hb',_⟩ := mem_filter.mp hb'
      obtain ⟨hc,hkc⟩ := mem_filter.mp hc
      have h1 := hd a ha b hb'
      have h2 := hd a ha c hc
      rw [hr a ha, hr b hb'] at h1
      rw [hr a ha, hr c hc] at h2
      have hspan := triple X a b c (r a) (r b) (r c) hx (hs a ha).1 hab hbc
        (hs c hc).2.le (hroot a ha).1 (mono a ha b hb' hab)
        (mono b hb' c hc hbc) (hroot c hc).2 h1 h2
      have step : c/X < a/X + 3 := by
        change (a/X - 16*X^5)/3 = k at hka
        change (c/X - 16*X^5)/3 = k at hkc
        have := bounds a ha
        omega
      have hl := Nat.div_mul_le_self a X
      have hu := (Nat.div_lt_iff_lt_mul hx).mp step
      rw [Nat.add_mul] at hu
      omega
    _ = _ := by simp only [sum_const, smul_eq_mul, t, card_range]; ring

end CubicSpacing047363

theorem OMA.solution : OMA.R_oeis_a047363_R1_H2_R3.H2 := by
  intro X a b c u v w hx ha hab hbc hc hu huv hvw hw h₁ h₂
  have h := CubicSpacing047363.triple X a b c u v w hx ha hab hbc hc hu huv hvw hw h₁ h₂
  omega
