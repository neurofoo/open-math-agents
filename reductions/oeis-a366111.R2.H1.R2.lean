import OMAReductions.R_oeis_a366111_R2
import Mathlib

-- Reduction oeis-a366111.R2.H1.R2 of step oeis-a366111.R2.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A366111

/-!
At a stop after the descent x(x+1) → x, each factorization x = a*b
with a ≥ 2 imposes r(r+j) = j*x*(b+1), 2 < r < x, 0 < j < a.
For odd x the tests exclude all prime powers. For even x = 2b the
test a = 2 forces a negative Pell orbit. Descending that orbit gives
b = 0 or 2 modulo 12, so the test a = 4 applies too. Comparing its
solutions with the first forces j = 3 and then b = 0 modulo 12.

H1 asks for extension only on odd survivors of the arithmetic tests.
H2 is purely Diophantine and has no reference to the greedy sequence.
-/

namespace OMA.R_oeis_a366111_R2_H1_R2
open OMA.S_oeis_a366111

def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ x → Odd x →
    (∀ p k : ℕ, p.Prime → x ≠ p^k) →
    (∀ a b : ℕ, 2 ≤ a → 1 ≤ b → x = a*b →
      ∃ r j : ℕ, 2 < r ∧ r < x ∧ 0 < j ∧ j < a ∧ r*(r+j) = j*(x*(b+1))) →
    (terms n).headD 0 = x*(x+1) →
    OMA.S_oeis_a366111.next (terms n) = x →
    0 < OMA.S_oeis_a366111.next (terms (n+1))

def H2 : Prop :=
  ∀ b r s : ℕ, 0 < b → 12 ∣ b →
    r*(r+1) = 2*b*(b+1) → s*(s+3) ≠ 3*b*(b+2)

-- Credit: @Zihanbubu. Source: https://oeis.org/A366111.
-- Earlier exits through the lemma exits are from #403779 (tally).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403779
-- The maximal neighbor argument is from @treybeathard-jpg's R2.
-- See also @RodimusGPT, note 3212253.
lemma early (n : ℕ) : 1 ∈ terms n ∧ 2 ∈ terms n := by
  induction n with
  | zero => simp [terms]
  | succ n ih => rw [terms]; exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

lemma chosen (l : List ℕ) (x : ℕ)
    (h : OMA.S_oeis_a366111.next l = x) (hp : 0 < x) : x ∉ l := by
  let S := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < ((k : ℤ) - l.headD 0).natAbs ∧
    ((k : ℤ) - l.headD 0).natAbs ∣ k * l.headD 0}
  change sInf S = x at h
  have hn : S.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty.mp e, Nat.sInf_empty] at h
    omega
  exact h ▸ (Nat.sInf_mem hn).2.1

lemma prior (n x y : ℕ) (hp : 0 < x) (hx : x ∉ terms n) (hy : y ∈ terms n)
    (last : (terms n).headD 0 ≠ y) (big : x+1 < y) (dvd : y-x ∣ x*y) :
    ∃ k < n, (terms k).headD 0 = y ∧
      ∃ r, OMA.S_oeis_a366111.next (terms k) = r ∧
        2 < r ∧ r < x ∧ y-r ∣ r*y := by
  induction n with
  | zero =>
    simp [terms] at hy hx
    omega
  | succ n ih =>
    rw [terms,List.mem_cons] at hx hy
    rw [terms,List.headD_cons] at last
    have hm := hy.resolve_left (Ne.symm last)
    have hn : x ∉ terms n := fun e => hx (.inr e)
    by_cases he : (terms n).headD 0 = y
    · let S := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ 1 < ((k : ℤ) - (terms n).headD 0).natAbs ∧
        ((k : ℤ) - (terms n).headD 0).natAbs ∣ k * (terms n).headD 0}
      have elt : x ∈ S := by
        have e : ((x : ℤ) - (terms n).headD 0).natAbs = y-x := by omega
        refine ⟨?_,hn,?_,?_⟩
        · exact hp
        · omega
        · rwa [e,he]
      let r := OMA.S_oeis_a366111.next (terms n)
      have hr : r ∈ S := Nat.sInf_mem ⟨x,elt⟩
      have le : r ≤ x := Nat.sInf_le elt
      have lt : r < x := lt_of_le_of_ne le (fun e => hx (.inl e.symm))
      have three : 2 < r := by
        have pr := hr.1
        have a : r ≠ 1 := fun e => hr.2.1 (e.symm ▸ (early n).1)
        have b : r ≠ 2 := fun e => hr.2.1 (e.symm ▸ (early n).2)
        omega
      refine ⟨n,by omega,he,r,rfl,three,lt,?_⟩
      have e : ((r : ℤ) - (terms n).headD 0).natAbs = y-r := by omega
      have u := hr.2.2.2
      rwa [e,he] at u
    · obtain ⟨k,hk,t⟩ := ih hn hm he
      exact ⟨k,by omega,t⟩

lemma no_prime_exit {x r : ℕ} (p : x.Prime) (hr : 2 < r)
    (lt : r < x) (h : 2*x-r ∣ r*(2*x)) : False := by
  have co : (2*x-r).Coprime x := by
    apply Nat.Coprime.symm
    apply p.coprime_iff_not_dvd.mpr
    intro hd
    have u : x ∣ r := (Nat.dvd_sub_iff_right (by omega) (dvd_mul_left x 2)).mp hd
    exact (not_le_of_gt lt) (Nat.le_of_dvd (by omega) u)
  rw [← mul_assoc] at h
  have f := co.dvd_of_dvd_mul_right h
  have g : 2*x-r ∣ (2*x-r)*2 + r*2 := dvd_add (dvd_mul_right _ _) f
  rw [show (2*x-r)*2 + r*2 = 4*x by omega] at g
  have := Nat.le_of_dvd (by decide : 0 < 4) (co.dvd_of_dvd_mul_right g)
  omega

lemma exits :
  ∀ n x : ℕ, 2 ≤ x → (terms n).headD 0 = x*(x+1) →
    OMA.S_oeis_a366111.next (terms n) = x →
    OMA.S_oeis_a366111.next (terms (n+1)) = 0 →
    ¬ x.Prime ∧ ∀ y : ℕ, x+1 < y → y < x*(x+1) → y-x ∣ x*y →
      ∃ k < n, (terms k).headD 0 = y ∧
        ∃ r, OMA.S_oeis_a366111.next (terms k) = r ∧
          2 < r ∧ r < x ∧ y-r ∣ r*y := by
  intro n x hx head step stop
  have h := chosen _ x step (by omega)
  have ob (y : ℕ) (big : x+1 < y) (small : y < x*(x+1)) (dv : y-x ∣ x*y) :
      ∃ k < n, (terms k).headD 0 = y ∧
        ∃ r, OMA.S_oeis_a366111.next (terms k) = r ∧
          2 < r ∧ r < x ∧ y-r ∣ r*y := by
    apply prior n x y (by omega) h _ (by omega) big dv
    by_contra hn
    rw [terms,step] at stop
    let S := {q : ℕ | 0 < q ∧ q ∉ x :: terms n ∧ 1 < ((q : ℤ) - x).natAbs ∧
      ((q : ℤ) - x).natAbs ∣ q*x}
    have hy : y ∈ S := by
      have e : ((y : ℤ) - x).natAbs = y-x := by omega
      refine ⟨by omega,by simp [hn, show y ≠ x by omega],by omega,?_⟩
      rwa [e,mul_comm y x]
    have pos : 0 < sInf S := (Nat.sInf_mem (s := S) ⟨y,hy⟩).1
    change sInf S = 0 at stop
    omega
  refine ⟨?_,ob⟩
  intro p
  obtain ⟨k,_,_,r,_,hr,lt,dv⟩ := ob (2*x) (by omega) (by nlinarith)
    (by rw [show 2*x-x=x by omega]; exact dvd_mul_right _ _)
  exact no_prime_exit p hr lt dv

-- Related one-rectangle observation by @ckpxgfnksd-max, note 3356494.
-- The prime-power argument below develops my checker notes 3356506 and 3356596.
lemma rectangle {x a b r : ℕ} (ha : 2 ≤ a) (h : x = a*b)
    (hr : 2 < r) (hlt : r < x)
    (dv : x*(b+1)-r ∣ r*(x*(b+1))) :
    ∃ j : ℕ, 0 < j ∧ j < a ∧ r*(r+j) = j*(x*(b+1)) := by
  let y := x*(b+1)
  change y-r ∣ r*y at dv
  have hy : y = x*b+x := by unfold y; ring
  have hi : x*b < y-r := by omega
  have step : y-r ∣ r*r := by
    have z := Nat.dvd_sub dv (dvd_mul_left (y-r) r)
    rwa [← Nat.mul_sub, show y-(y-r)=r by omega] at z
  obtain ⟨j,hj⟩ := step
  have pos : 0 < j := by
    by_contra! bad
    rw [show j=0 by omega, mul_zero] at hj
    have := Nat.mul_pos (by omega : 0 < r) (by omega : 0 < r)
    omega
  have small : j < a := by
    by_contra! bad
    have u := Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < a)
    rw [show a*(x*b)=x*x by rw [h]; ring] at u
    have v := Nat.mul_le_mul_left (y-r) bad
    rw [Nat.mul_comm (y-r) a] at v
    have : r*r < x*x := by nlinarith
    omega
  refine ⟨j,pos,small,?_⟩
  change r*(r+j) = j*y
  rw [Nat.mul_add, hj, ← Nat.add_mul, Nat.sub_add_cancel (by omega : r ≤ y), Nat.mul_comm]

lemma power_test {p b k x r j : ℕ} (hp : p.Prime) (hb : p ∣ b)
    (h : x = p*b) (he : x = p^k) (hr : 2 < r) (hlt : r < x)
    (pos : 0 < j) (small : j < p) (prod : r*(r+j) = j*(x*(b+1))) :
    p = 2 := by
  have hx : 0 < x := by omega
  have divides : x ∣ r*(r+j) := by
    rw [prod]
    exact dvd_mul_of_dvd_right (dvd_mul_right x (b+1)) j
  have nj : ¬ p ∣ j := fun d => (not_le_of_gt small) (Nat.le_of_dvd pos d)
  have da : x ∣ r+j := by
    rw [he] at divides ⊢
    by_cases d : p ∣ r
    · have cp := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ r+j from
        fun w => nj ((Nat.dvd_add_right d).mp w))
      have dr : x ∣ r := by rw [he]; exact (cp.pow_left k).dvd_of_dvd_mul_right divides
      have := Nat.le_of_dvd (by omega : 0 < r) dr
      omega
    · exact ((hp.coprime_iff_not_dvd.mpr d).pow_left k).dvd_of_dvd_mul_left divides
  have px : p ≤ x := Nat.le_of_dvd hx ⟨b,h⟩
  have e : r+j=x := by
    have lo := Nat.le_of_dvd (by omega : 0 < r+j) da
    by_contra bad
    have q : x ∣ r+j-x := Nat.dvd_sub da (dvd_refl x)
    have := Nat.le_of_dvd (by omega : 0 < r+j-x) q
    omega
  rw [e, show j*(x*(b+1)) = j*(b+1)*x by ring] at prod
  have rj := Nat.eq_of_mul_eq_mul_right hx prod
  have t : x = j*(b+2) := by rw [← e,rj]; ring
  have pp : p ∣ j*(b+2) := by rw [← t]; exact ⟨b,h⟩
  have two := (Nat.dvd_add_right hb).mp ((hp.dvd_mul.mp pp).resolve_left nj)
  have top := Nat.le_of_dvd (by decide : 0 < 2) two
  have := hp.two_le
  omega

/-- One backwards step of the Pell recurrence, with no truncated subtraction. -/
lemma back {b r u v : ℕ} (e : r*(r+1) = 2*b*(b+1))
    (a : 3*b = 2*r+u) (c : 3*r = 4*b+1+v) :
    v*(v+1) = 2*u*(u+1) := by
  have he : (r:ℤ)*((r:ℤ)+1) = 2*(b:ℤ)*((b:ℤ)+1) := by exact_mod_cast e
  have hu : (u:ℤ) = 3*(b:ℤ)-2*(r:ℤ) := by omega
  have hv : (v:ℤ) = 3*(r:ℤ)-4*(b:ℤ)-1 := by omega
  have out : (v:ℤ)*((v:ℤ)+1) = 2*(u:ℤ)*((u:ℤ)+1) := by
    rw [hv,hu]
    linear_combination he
  exact_mod_cast out

set_option maxHeartbeats 800000 in
lemma residues (b : ℕ) : ∀ r : ℕ, r*(r+1) = 2*b*(b+1) →
    (b%12 = 0 ∧ r%12 = 0) ∨ (b%12 = 2 ∧ r%12 = 3) ∨
    (b%12 = 2 ∧ r%12 = 8) ∨ (b%12 = 0 ∧ r%12 = 11) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro r e
    by_cases zero : b = 0
    · subst b
      have er : r = 0 := by nlinarith
      exact .inl ⟨rfl,by rw [er]; decide⟩
    have hb : 0 < b := by omega
    have rb : b < r := by
      by_contra! bad
      have h := Nat.mul_le_mul bad (by omega : r+1 ≤ b+1)
      nlinarith
    have h₁ : 2*r ≤ 3*b := by
      by_contra! bad
      have h := Nat.mul_le_mul (by omega : 3*b+1 ≤ 2*r) (by omega : 3*b+3 ≤ 2*(r+1))
      nlinarith
    have h₂ : 4*b+1 ≤ 3*r := by
      by_contra! bad
      have h := Nat.mul_le_mul (by omega : 3*r ≤ 4*b) (by omega : 3*(r+1) ≤ 4*b+3)
      nlinarith
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h₂
    have priorPair := ih u (by omega) v (back e hu hv)
    have eb : b = 3*u+2*v+2 := by omega
    have er : r = 4*u+3*v+3 := by omega
    rcases priorPair with h|h|h|h
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
    · exact Or.inl ⟨by omega,by omega⟩

set_option maxHeartbeats 800000 in
/-- Of the three possible second exits, the first two fall strictly
between consecutive values. The third forces a factor of three in b(b+2). -/
lemma compare_exits {b r s j : ℕ} (hb : 0 < b) (hr : r < 2*b)
    (e : r*(r+1) = 2*b*(b+1)) (lo : 0 < j) (hi : j < 4)
    (g : s*(s+j) = j*b*(b+2)) :
    j = 3 ∧ 12 ∣ b := by
  have rb : b < r := by
    by_contra! bad
    have h := Nat.mul_le_mul bad (by omega : r+1 ≤ b+1)
    nlinarith
  have three : j = 3 := by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with h₁|h₂|h₃
    · subst j
      rcases le_or_gt s b with h|h
      · have z := Nat.mul_le_mul h (by omega : s+1 ≤ b+1)
        nlinarith
      · have z := Nat.mul_le_mul (by omega : b+1 ≤ s) (by omega : b+2 ≤ s+1)
        nlinarith
    · subst j
      rcases le_or_gt s r with h|h
      · have z := Nat.mul_le_mul h (by omega : s+2 ≤ r+2)
        nlinarith
      · have z := Nat.mul_le_mul (by omega : r+1 ≤ s) (by omega : r+3 ≤ s+2)
        nlinarith
    · exact h₃
  refine ⟨three,?_⟩
  subst j
  have ds : 3 ∣ s := by
    have d : 3 ∣ s*(s+3) := ⟨b*(b+2), by rw [g,mul_assoc]⟩
    rcases Nat.prime_three.dvd_mul.mp d with h|h <;> omega
  obtain ⟨w,hw⟩ := ds
  have dd : 3 ∣ b*(b+2) := by
    refine ⟨w*(w+1),?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [← mul_assoc 3 b,← g,hw]
    ring
  have modb : b%12 = 0 ∨ b%12 = 2 := by
    rcases residues b r e with h|h|h|h <;> omega
  rcases Nat.prime_three.dvd_mul.mp dd with h|h <;> omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a366111_R2.H1 := by
  intro oddCase pell n x hx head step
  by_contra bad
  obtain ⟨np,priorExit⟩ := exits n x hx head step (by omega)
  have tests (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (h : x = a*b) :
      ∃ r j : ℕ, 2 < r ∧ r < x ∧ 0 < j ∧ j < a ∧ r*(r+j) = j*(x*(b+1)) := by
    have bx : b < x := by nlinarith
    have u : x+1 < x*(b+1) := by nlinarith
    have v : x*(b+1) < x*(x+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have dv : x*(b+1)-x ∣ x*(x*(b+1)) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel,h]
      exact ⟨a*(b+1),by ring⟩
    obtain ⟨_,_,_,r,_,hr,lt,div⟩ := priorExit _ u v dv
    obtain ⟨j,pos,small,prod⟩ := rectangle ha h hr lt div
    exact ⟨r,j,hr,lt,pos,small,prod⟩
  rcases Nat.even_or_odd x with evenX|oddX
  · obtain ⟨b,hb⟩ := evenX
    have xeq : x = 2*b := by omega
    have bp : 0 < b := by omega
    obtain ⟨r,j,_,hr,lo,hi,e⟩ := tests 2 b (by decide) bp xeq
    rw [show j = 1 by omega,one_mul,xeq] at e
    have be : b = 2*(b/2) := by
      rcases residues b r e with hh|hh|hh|hh <;> omega
    obtain ⟨s,k,_,_,pos,lt,g⟩ := tests 4 (b/2) (by decide) (by omega) (by omega)
    have z : s*(s+k) = k*b*(b+2) := by
      rw [g,xeq]
      calc
        _ = k*b*(2*(b/2)+2) := by ring
        _ = _ := by rw [← be]
    obtain ⟨three,dv⟩ := compare_exits bp (by omega : r < 2*b) e pos lt z
    rw [three] at z
    exact pell b r s bp dv e z
  · have noPower (p k : ℕ) (hp : p.Prime) : x ≠ p^k := by
      intro he
      cases k with
      | zero => rw [pow_zero] at he; omega
      | succ k =>
        cases k with
        | zero => rw [pow_one] at he; exact np (he.symm ▸ hp)
        | succ k =>
          let b := p^(k+1)
          have h : x = p*b := by rw [he,pow_succ]; exact Nat.mul_comm _ _
          have db : p ∣ b := by
            unfold b
            rw [pow_succ]
            exact dvd_mul_left _ _
          have pos : 0 < b := pow_pos hp.pos _
          obtain ⟨r,j,hr,lt,jp,small,prod⟩ := tests p b hp.two_le pos h
          have ep := power_test hp db h he hr lt jp small prod
          rw [ep] at h
          obtain ⟨w,hw⟩ := oddX
          omega
    exact bad (oddCase n x hx oddX noPower tests head step)

end OMA.R_oeis_a366111_R2_H1_R2
