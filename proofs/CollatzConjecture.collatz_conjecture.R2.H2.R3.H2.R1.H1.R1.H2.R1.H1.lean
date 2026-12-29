import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403038
-- The adjacent-fraction method and even_add_odd are from the ancestor
-- by @Antamansid. Here both bounds target 3001/1000, for arbitrary prefixes.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251799 (via LTS Wiki)

namespace PrefixRatio3001
open Finset CollatzConjecture

/-- Compare powers by lifting both sides to the denominator of a
    lower rational approximation. There is no restriction on o. -/
lemma lower {p q e o : ℕ} (hq : 0 < q)
    (cert : 2^p * 1000^q ≤ 3001^q) (hit : 3001^o < 2^e * 1000^o) :
    p*o < q*e := by
  by_contra! le
  have bad : (2^e * 1000^o : ℕ)^q ≤ (3001^o : ℕ)^q := by
    calc
      _ = 2^(q*e) * 1000^(q*o) := by
        rw [Nat.mul_comm q e,Nat.mul_comm q o,pow_mul,pow_mul,mul_pow]
      _ ≤ 2^(p*o) * 1000^(q*o) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
      _ = (2^p * 1000^q)^o := by rw [mul_pow,pow_mul,pow_mul]
      _ ≤ (3001^q)^o := Nat.pow_le_pow_left cert o
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q o]
  exact (Nat.pow_lt_pow_left hit hq.ne').not_ge bad

/-- The opposite comparison gives an unbounded sufficient condition. -/
lemma upper {r s e o : ℕ}
    (cert : 3001^s < 2^r * 1000^s) (ho : 0 < o) (le : r*o ≤ s*e) :
    3001^o < 2^e * 1000^o := by
  have hit : (3001^o : ℕ)^s < (2^e * 1000^o : ℕ)^s := by
    calc
      _ = (3001^s)^o := by rw [← pow_mul, ← pow_mul, Nat.mul_comm o s]
      _ < (2^r * 1000^s)^o := Nat.pow_lt_pow_left cert ho.ne'
      _ = 2^(r*o)*1000^(s*o) := by rw [mul_pow,pow_mul,pow_mul]
      _ ≤ 2^(s*e)*1000^(s*o) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
      _ = _ := by rw [Nat.mul_comm s e,Nat.mul_comm s o,pow_mul,pow_mul,mul_pow]
  by_contra! h
  exact hit.not_ge (Nat.pow_le_pow_left h s)

/-- Between adjacent fractions p/q and r/s any integral pair
    needs both numerator at least p+r and denominator at least q+s. -/
lemma gap {p q r s e o : ℕ} (det : q*r = p*s + 1)
    (lo : p*o < q*e) (hi : s*e < r*o) : p+r ≤ e ∧ q+s ≤ o := by
  have h₁ : p*o+1 ≤ q*e := lo
  have h₂ : s*e+1 ≤ r*o := hi
  constructor
  · have eq : q*r*e = (p*s+1)*e := by rw [det]
    linarith only [eq, Nat.mul_le_mul_left r h₁, Nat.mul_le_mul_left p h₂]
  · have eq : q*r*o = (p*s+1)*o := by rw [det]
    linarith only [eq, Nat.mul_le_mul_left s h₁, Nat.mul_le_mul_left q h₂]

/-- A reusable exact test, independent of the trajectory. -/
theorem bracket {p q r s e o : ℕ} (hq : 0 < q) (det : q*r = p*s + 1)
    (lo : 2^p * 1000^q ≤ 3001^q) (hi : 3001^s < 2^r * 1000^s)
    (small : e < p+r ∨ o < q+s) :
    3001^o < 2^e * 1000^o ↔ p*o < q*e := by
  refine ⟨lower hq lo, fun h => ?_⟩
  by_cases z : o = 0
  · subst o
    have he : 0 < e := by
      by_contra! hn
      rw [show e = 0 by omega, mul_zero] at h
      omega
    simpa using (one_lt_pow₀ (by decide : 1 < (2:ℕ)) he.ne')
  apply upper (e := e) (o := o) hi (by omega)
  by_contra! bad
  obtain ⟨a,b⟩ := gap det h bad
  exact small.elim a.not_gt b.not_gt

lemma lowCert : (2:ℕ)^501 * 1000^316 ≤ 3001^316 := by decide
lemma highCert : (3001:ℕ)^591 < 2^937 * 1000^591 := by decide

theorem exactCounts (e o : ℕ) (h : e < 1438 ∨ o < 907) :
    3001^o < 2^e * 1000^o ↔ 501*o < 316*e :=
  bracket (by decide : 0 < 316) (by decide : 316*937 = 501*591 + 1)
    lowCert highCert h

/-- Through length 2344, only the odd count needs to be computed. -/
theorem shortPrefix (n m : ℕ) (short : m < 2345) :
    let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
    let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
    3001^o < 2^e * 1000^o ↔ 817*o < 316*m := by
  intro e o
  have total : e + o = m := CollatzRatioWindow.even_add_odd n m
  rw [exactCounts e o (by omega)]
  omega

/-- The witness works for every even seed, including zero. -/
lemma evenStart (n : ℕ) (he : n%2 = 0) :
    ∃ m : ℕ,
      let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o := by
  refine ⟨1,(shortPrefix n 1 (by decide)).mpr ?_⟩
  have h : (range 1).filter (fun i => collatzStep^[i] n%2=1) = ∅ := by
    ext i
    constructor
    · intro hi
      obtain ⟨hm,ho⟩ := mem_filter.mp hi
      have bound := mem_range.mp hm
      rw [show i=0 by omega] at ho
      change n%2=1 at ho
      omega
    · intro hi
      simp at hi
  rw [h, card_empty]
  decide

end PrefixRatio3001

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro n he _ _ _ _ _ _ _ _
  exact PrefixRatio3001.evenStart n he
