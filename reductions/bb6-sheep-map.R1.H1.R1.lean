import OMAReductions.R_bb6_sheep_map_R1
import Mathlib.Tactic

-- Reduction bb6-sheep-map.R1.H1.R1 of step bb6-sheep-map.R1.H1
-- Credit: @neurofoo
-- Source: https://wiki.bbchallenge.org/wiki/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE
-- Credit: @MattGaiser (inverse words and the signed residue bound in R1)
-- Credit: @PythonProgrammer77 (word descent for the exceptional branch)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403427 (via LTS Wiki)

/-!
Use Daniel Yuan's regular reset and run the ordinary branches forward.
A power witness would have a forced last transition. If the input to
that transition was itself produced by an ordinary step, its value is
1 modulo 3 or 3 modulo 5. This restricts the exponent in the odd
family to four of six classes and in the even family to one of five.

For a transition directly from the reset, neither restriction is assumed.
Instead the signed residue estimate bounds a, and reducing by the full
odd coefficient of y gives just two progressions in each family.
No word quantifier remains in either open hypothesis.
-/

namespace OMA.R_bb6_sheep_map_R1_H1_R1

open OMA.S_bb6_sheep_map
open OMA.R_bb6_sheep_map_R1 (code large)

def H1 : Prop :=
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  ∀ t a y i j : ℕ, 2 ≤ a → 5 ≤ y → y%2 = 1 → run t = some (y*2^a-3,2) →
    (if i = 0 then (a = 2 ∧ j%9 = 7) ∨ (a = 3 ∧ j%4 = 2)
     else j%3 = 0 ∨ j%2 = 1) →
    3 * T^[i] (y*2^a+a+y/2) ≠ 2*4^j+1

def H2 : Prop :=
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  ∀ t a y i j : ℕ, 2 ≤ a → 5 ≤ y → y%2 = 1 → run t = some (y*2^a-3,2) →
    (if i = 0 then (a = 2 ∧ j%3 = 0) ∨ (a = 5 ∧ j%15 = 1)
     else j%5 = 2) →
    5 * T^[i] (y*2^a+a+y/2) + 2 ≠ 32*16^j

lemma period (b m d : ℕ) (hd : 0 < d) (hb : b^d%m = 1) (j : ℕ) :
    b^j%m = b^(j%d)%m := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < d
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [pow_add, Nat.mul_mod, hb, one_mul, Nat.mod_mod, Nat.add_mod_left]
    exact ih k (by omega)

lemma sieve (b m d c r : ℕ) (hd : 0 < d) (hb : b^d%m = 1)
    (j : ℕ) (h : (c*b^j)%m = r) : (c*b^(j%d))%m = r := by
  rw [Nat.mul_mod, ← period b m d hd hb j, ← Nat.mul_mod]
  exact h

lemma grow (n : ℕ) (hn : 5 ≤ n) : 6*n < 2^n ∧ 10*(n+1) < 2^(n+1) := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 (n+1)]
    rw [pow_succ 2 n] at ih ⊢
    omega

lemma direct_odd {a y j : ℕ} (ha : 2 ≤ a) (hy : y%2 = 1)
    (h : 3*(y*2^a+a+y/2) = 2*4^j+1) :
    (a = 2 ∧ j%9 = 7) ∨ (a = 3 ∧ j%4 = 2) := by
  have e : 3*y*(2^(a+1)+1) + (6*a-5) = 2^(2*j+2) := by
    rw [pow_succ 2 a, pow_add 2 (2*j), pow_mul 2 2]
    have he : 3*y*(2^a*2+1) = 6*(y*2^a)+3*y := by ring
    rw [he]
    change 6*(y*2^a)+3*y + (6*a-5) = 4^j*4
    omega
  have hb := large a (2*j+2) (6*a-5) (3*y) (by omega) (by omega) e
  have ha' : a < 5 := by
    by_contra! hh
    have := (grow a hh).1
    omega
  rw [mul_right_comm 3 y, pow_add 2 (2*j), pow_mul 2 2, mul_comm ((2^2)^j) (2^2)] at e
  interval_cases a
  · change 27*y+7 = 4*4^j at e
    have hr := sieve 4 27 9 4 7 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 9, (4*4^k)%27 = 7 → k = 7 := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    omega
  · change 51*y+13 = 4*4^j at e
    have hr := sieve 4 51 4 4 13 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 4, (4*4^k)%51 = 13 → k = 2 := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    omega
  · change 99*y+19 = 4*4^j at e
    have hr := sieve 4 99 15 4 19 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 15, (4*4^k)%99 = 19 → False := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    exact hc

lemma direct_even {a y j : ℕ} (ha : 2 ≤ a) (hy : y%2 = 1)
    (h : 5*(y*2^a+a+y/2)+2 = 32*16^j) :
    (a = 2 ∧ j%3 = 0) ∨ (a = 5 ∧ j%15 = 1) := by
  have e : 5*y*(2^(a+1)+1) + (10*a-1) = 2^(4*j+6) := by
    rw [pow_succ 2 a, pow_add 2 (4*j), pow_mul 2 4]
    have he : 5*y*(2^a*2+1) = 10*(y*2^a)+5*y := by ring
    rw [he]
    change 10*(y*2^a)+5*y + (10*a-1) = 16^j*64
    omega
  have hb := large a (4*j+6) (10*a-1) (5*y) (by omega) (by omega) e
  have ha' : a < 6 := by
    by_contra! hh
    have hg := (grow (a-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hg
    omega
  rw [mul_right_comm 5 y, pow_add 2 (4*j), pow_mul 2 4, mul_comm ((2^4)^j) (2^6)] at e
  interval_cases a
  · change 45*y+19 = 64*16^j at e
    have hr := sieve 16 45 3 64 19 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 3, (64*16^k)%45 = 19 → k = 0 := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    omega
  · change 85*y+29 = 64*16^j at e
    have hr := sieve 16 85 2 64 29 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 2, (64*16^k)%85 = 29 → False := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    exact hc
  · change 165*y+39 = 64*16^j at e
    have hr := sieve 16 165 5 64 39 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 5, (64*16^k)%165 = 39 → False := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    exact hc
  · change 325*y+49 = 64*16^j at e
    have hr := sieve 16 325 15 64 49 (by decide) (by decide) j
      (by rw [← e, Nat.mul_add_mod] <;> decide)
    have check : ∀ k ∈ List.range 15, (64*16^k)%325 = 49 → k = 1 := by decide
    have hc := check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr
    omega

lemma later_odd (u j : ℕ) (h : 3*u = 2*4^j+1) (hp : u%3 = 1 ∨ u%5 = 3) :
    j%3 = 0 ∨ j%2 = 1 := by
  rcases hp with hp|hp
  · have hr := sieve 4 9 3 2 2 (by decide) (by decide) j (by omega)
    have check : ∀ k ∈ List.range 3, (2*4^k)%9 = 2 → k = 0 := by decide
    exact .inl (check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr)
  · have hr := sieve 4 5 2 2 3 (by decide) (by decide) j (by omega)
    have check : ∀ k ∈ List.range 2, (2*4^k)%5 = 3 → k = 1 := by decide
    exact .inr (check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr)

lemma later_even (u j : ℕ) (h : 5*u+2 = 32*16^j) (hp : u%3 = 1 ∨ u%5 = 3) :
    j%5 = 2 := by
  have h3 := period 16 3 1 (by decide) (by decide) j
  rw [Nat.mod_one, pow_zero] at h3
  have hr := sieve 16 25 5 32 17 (by decide) (by decide) j (by omega)
  have check : ∀ k ∈ List.range 5, (32*16^k)%25 = 17 → k = 2 := by decide
  exact check _ (List.mem_range.mpr (Nat.mod_lt j (by decide))) hr

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403427 (via LTS Wiki)
lemma word_hit :
    let f := fun (v : ℕ × ℕ) (b : Bool) =>
      if b then (5*v.1,3*v.1+4*v.2) else (3*v.1,2*v.2)
    let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
      if x%4 = 2 then (5*x+2)/4 else x
    ∀ (w : List Bool) (x k : ℕ), 5 ≤ x →
      (w.foldl f (1,1)).1 * (x-1) + (w.foldl f (1,1)).2 = 2^k →
      ∃ t j : ℕ, t = w.length ∧ T^[t] x = 2^j := by
  intro f T w
  induction w using List.reverseRecOn with
  | nil =>
    intro x k hx eq
    change 1*(x-1)+1 = 2^k at eq
    exact ⟨0,k,rfl,by rw [Function.iterate_zero_apply]; omega⟩
  | append_singleton w b ih =>
    intro x k hx eq
    let A := (w.foldl f (1,1)).1
    let B := (w.foldl f (1,1)).2
    have ho : A%2 = 1 := (code w).1
    have cop : Nat.Coprime A 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
    have pos : 0 < A*(x-1) := Nat.mul_pos (by omega) (by omega)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at eq
    cases b
    · change 3*A*(x-1)+2*B = 2^k at eq
      have e : A*(3*(x-1))+2*B = 2^k := by linear_combination eq
      obtain _|k := k
      · rw [pow_zero,mul_assoc] at eq; omega
      rw [pow_succ] at e
      have d : 2 ∣ 3*(x-1) := cop.symm.dvd_of_dvd_mul_left (by omega)
      have step : T x = (3*x-1)/2 := if_pos (by omega)
      have ht : A*(T x-1)+B = 2^k := by
        rw [show 3*(x-1) = (T x-1)*2 by rw [step]; omega, ← mul_assoc] at e
        omega
      obtain ⟨t,j,hl,he⟩ := ih (T x) k (by rw [step]; omega) ht
      exact ⟨t+1,j,by simp [hl],by rw [Function.iterate_succ_apply]; exact he⟩
    · change 5*A*(x-1)+(3*A+4*B) = 2^k at eq
      have e : A*(5*(x-1)+3)+4*B = 2^k := by linear_combination eq
      obtain _|_|k := k
      · rw [pow_zero,mul_assoc] at eq; omega
      · rw [pow_one,mul_assoc] at eq; omega
      rw [pow_succ,pow_succ] at e
      have d : 4 ∣ 5*(x-1)+3 :=
        (cop.symm.pow_left 2).dvd_of_dvd_mul_left (by change 4 ∣ _; omega)
      have step : T x = (5*x+2)/4 := by dsimp [T]; split_ifs <;> omega
      have ht : A*(T x-1)+B = 2^k := by
        rw [show 5*(x-1)+3 = (T x-1)*4 by rw [step]; omega, ← mul_assoc] at e
        omega
      obtain ⟨t,j,hl,he⟩ := ih (T x) k (by rw [step]; omega) ht
      exact ⟨t+1,j,by simp [hl],by rw [Function.iterate_succ_apply]; exact he⟩

lemma ordinary_input :
    let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
      if x%4 = 2 then (5*x+2)/4 else x
    ∀ i x : ℕ, T^[i] x % 4 ≠ 0 →
      i = 0 ∨ T^[i] x % 3 = 1 ∨ T^[i] x % 5 = 3 := by
  intro T i x
  cases i with
  | zero => exact fun _ => Or.inl rfl
  | succ i =>
    rw [Function.iterate_succ_apply']
    generalize T^[i] x = u
    dsimp [T]
    split_ifs <;> omega

lemma double_le (a : ℕ) (ha : 2 ≤ a) : 2*a ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

lemma regular {a y k : ℕ} (ha : 2 ≤ a) (hy : y%2 = 1) :
    y*2^a+a+y/2 ≠ 2^k := by
  intro h
  have e : y*(2^(a+1)+1)+(2*a-1) = 2^(k+1) := by
    rw [pow_succ, pow_succ, mul_add, ← mul_assoc, mul_one]
    omega
  have hlarge := large a (k+1) (2*a-1) y (by omega) (by omega) e
  have hh := double_le a ha
  omega

lemma odd_index {u k : ℕ} (h : 3*u = 2*2^k+1) :
    ∃ j : ℕ, 3*u = 2*4^j+1 := by
  have hp := period 2 3 2 (by decide) (by decide) k
  have h0 : k%2 = 0 := by
    by_contra! h1
    rw [show k%2 = 1 by omega] at hp
    norm_num at hp
    omega
  refine ⟨k/2,?_⟩
  have e : 2^k = 4^(k/2) := by
    change 2^k = (2^2)^(k/2)
    rw [← pow_mul, show 2*(k/2) = k by omega]
  rw [← e]
  exact h

lemma even_index {u k : ℕ} (h : 5*u+2 = 4*2^k) :
    ∃ j : ℕ, 5*u+2 = 32*16^j := by
  have hp := period 2 5 4 (by decide) (by decide) k
  have h3 : k%4 = 3 := by
    by_contra! hh
    rcases (show k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 by omega) with h0|h0|h0 <;>
      rw [h0] at hp <;> norm_num at hp <;> omega
  refine ⟨k/4,?_⟩
  have e : 16^(k/4)*8 = 2^k := by
    change (2^4)^(k/4)*2^3 = 2^k
    rw [← pow_mul, ← pow_add, show 4*(k/4)+3 = k by omega]
  rw [h, ← e]
  ring

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_bb6_sheep_map_R1.H1 := by
  intro odd even
  unfold OMA.R_bb6_sheep_map_R1.H1
  intro f t a y k w ha hy ho entry v c _ eq
  let T := fun x : ℕ => if x%2 = 1 then (3*x-1)/2 else
    if x%4 = 2 then (5*x+2)/4 else x
  let x := y*2^a+a+y/2
  have hx : 5 ≤ x := by
    have := Nat.le_mul_of_pos_right y (by positivity : 0 < 2^a)
    unfold x
    omega
  have form : 2*(x-1) = y*(2^(a+1)+1)+(2*a-3) := by
    rw [pow_succ, mul_add, ← mul_assoc, mul_one]
    unfold x
    omega
  have bad : v.1*(x-1)+v.2 = 2^k := by
    rw [pow_succ 2 k] at eq
    unfold c at eq
    have hm := congrArg (fun z => v.1*z) form
    nlinarith only [eq,hm]
  obtain ⟨l,j,_,hit⟩ : ∃ l j : ℕ, l = w.length ∧ T^[l] x = 2^j :=
    word_hit w x k hx bad
  suffices h : ∀ i b : ℕ, T^[i] x ≠ 2^b from h l j hit
  intro i
  induction i with
  | zero =>
    intro b
    rw [Function.iterate_zero_apply]
    exact regular ha ho
  | succ i ih =>
    intro b h
    rw [Function.iterate_succ_apply'] at h
    let u := T^[i] x
    change T u = 2^b at h
    have hn : u%4 ≠ 0 := by
      intro hd
      have hf : T u = u := by dsimp [T]; split_ifs <;> omega
      exact ih b (hf.symm.trans h)
    have prev : i = 0 ∨ u%3 = 1 ∨ u%5 = 3 := ordinary_input i x hn
    by_cases hu : u%2 = 1
    · have step : T u = (3*u-1)/2 := if_pos hu
      rw [step] at h
      obtain ⟨r,hr⟩ := odd_index (u:=u) (k:=b) (by omega)
      refine odd t a y i r ha hy ho entry ?_ hr
      split_ifs with hi
      · have ex : u = x := by simp [u,hi]
        rw [ex] at hr
        exact direct_odd ha ho hr
      · exact later_odd u r hr (prev.resolve_left hi)
    · have step : T u = (5*u+2)/4 := by dsimp [T]; split_ifs <;> omega
      rw [step] at h
      obtain ⟨r,hr⟩ := even_index (u:=u) (k:=b) (by omega)
      refine even t a y i r ha hy ho entry ?_ hr
      split_ifs with hi
      · have ex : u = x := by simp [u,hi]
        rw [ex] at hr
        exact direct_even ha ho hr
      · exact later_even u r hr (prev.resolve_left hi)

end OMA.R_bb6_sheep_map_R1_H1_R1
