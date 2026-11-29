import Std

/-! After swapping its two coordinate blocks, the binary Monsky matrix for
congruent-number curves with all prime factors 3 modulo 8 has blocks
[A, I; I, A + I]. In the regular cyclic tournament on
2h + 1 vertices, row i of A has ones in the next h positions and diagonal h
modulo 2. See Watkins et al., Ranks of quadratic twists of elliptic curves,
section 4.1 (https://www.dpmms.cam.ac.uk/~taf1000/papers/rankcongr.pdf).
The kernel has four vectors if 3 divides the number of vertices and one
vector otherwise. For the five-prime example, replacing 19 by a prime
congruent to 19 modulo 669768 preserves the directed edges by quadratic
reciprocity. Monsky's descent theorem identifies the computed nullity with
the 2-Selmer rank modulo rational 2-torsion. -/

namespace BSDCyclicMonsky

abbrev Bits := Bool × Bool
def zero : Bits := (false, false)
def plus (x y : Bits) : Bits := (x.1 ^^ y.1, x.2 ^^ y.2)

/-- The two primitive cube roots in F₄ act on pairs of binary coordinates. -/
def turn (b : Bool) (x : Bits) : Bits :=
  if b then (x.1 ^^ x.2, x.1) else (x.2, x.1 ^^ x.2)

local instance (P : Bits → Prop) [DecidablePred P] : Decidable (∀ u, P u) :=
  decidable_of_iff (∀ i j : Bool, P (i,j)) ⟨fun h ⟨i,j⟩ => h i j, fun h i j => h (i,j)⟩

/-- Sum of the next h entries of the cyclic coordinate vector. -/
def window (z : Nat → Bits) : Nat → Nat → Bits
  | 0, _ => zero
  | h+1, i => plus (window z h i) (z (i+h+1))

def Period {α : Type} (z : Nat → α) (n : Nat) : Prop := ∀ i, z (i+n) = z i
def phase (h : Nat) : Bool := decide (h % 2 = 1)

/-- With z=(x,y), these are the two block equations Ax=y and Ay=x+y. -/
def Kernel (h : Nat) (z : Nat → Bits) : Prop :=
  Period z (2*h+1) ∧ ∀ i,
    (if phase h then plus (window z h i) (z i) else window z h i) = turn false (z i)

def Eigen (h : Nat) (b : Bool) (z : Nat → Bits) : Prop :=
  ∀ i, window z h i = turn b (z i)

private theorem kernel_as_eigen (h : Nat) (z : Nat → Bits) :
    Kernel h z ↔ Period z (2*h+1) ∧ Eigen h (phase h) z := by
  have convert : ∀ (b : Bool) (u v : Bits),
      ((if b then plus u v else u) = turn false v) ↔ u = turn b v := by decide
  exact and_congr_right fun _ => forall_congr' fun i => convert _ _ _

private theorem slide (z : Nat → Bits) (h i : Nat) :
    plus (z (i+1)) (window z h (i+1)) = window z (h+1) i := by
  have first : ∀ x : Bits, plus x zero = plus zero x := by decide
  have assoc : ∀ x y t : Bits, plus x (plus y t) = plus (plus x y) t := by decide
  induction h with
  | zero => exact first _
  | succ h ih =>
    change plus _ (plus (window z h (i+1)) _) = plus (window z (h+1) i) _
    rw [assoc, ih, show i+1+h+1 = i+(h+1)+1 by omega]

private def mix (b : Bool) (u v : Bits) := plus (turn b u) (turn (!b) v)

private theorem local_recurrence {h : Nat} {b : Bool} {z : Nat → Bits}
    (per : Period z (2*h+1)) (eig : Eigen h b z) (i : Nat) :
    z (i+2) = mix b (z i) (z (i+1)) := by
  have solve : ∀ (e : Bool) (u v t : Bits), plus v (turn e v) = plus (turn e u) t →
      t = mix e u v := by decide
  have hop (j : Nat) : z (j+h+1) = mix b (z j) (z (j+1)) := by
    apply solve
    rw [← eig, ← eig]
    exact slide z h j
  have twice := hop (i+h+1)
  rw [show i+h+1+h+1 = (i+1)+(2*h+1) by omega, per (i+1),
    show i+h+1+1 = (i+1)+h+1 by omega, hop (i+1), hop i] at twice
  have recover : ∀ (e : Bool) (u v t : Bits),
      v = mix e (mix e u v) (mix e v t) → t = mix e u v := by decide
  exact recover b _ _ _ twice

private theorem constant_eigen_zero {h : Nat} {b : Bool} {z : Nat → Bits}
    (eig : Eigen h b z) (same : ∀ i, z (i+1) = z i) (i : Nat) : z i = zero := by
  have constant (j : Nat) : z (i+j) = z i := by
    induction j with
    | zero => rfl
    | succ j ih => exact (same (i+j)).trans ih
  have zz : ∀ u : Bits, plus u u = zero := by decide
  have zu : ∀ u : Bits, plus zero u = u := by decide
  have sums (k : Nat) : window z k i = zero ∨ window z k i = z i := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [window, show i+k+1 = i+(k+1) by omega, constant]
      rcases ih with hz | hu
      · exact Or.inr (hz ▸ zu _)
      · exact Or.inl (hu ▸ zz _)
  have rot : ∀ (e : Bool) (u : Bits), turn e u = zero ∨ turn e u = u → u = zero := by decide
  apply rot b
  rw [← eig]
  exact sums h

/-- Every periodic kernel vector advances by multiplication by one fixed cube root. -/
theorem advances {h : Nat} {b : Bool} {z : Nat → Bits}
    (per : Period z (2*h+1)) (eig : Eigen h b z) (i : Nat) : z (i+1) = turn b (z i) := by
  let d := fun j => plus (z (j+1)) (turn b (z j))
  have linear : ∀ (e : Bool) (u v w t : Bits),
      plus (plus u (turn e v)) (plus w (turn e t)) = plus (plus u w) (turn e (plus v t)) := by decide
  have de (k j : Nat) : window d k j = plus (window z k (j+1)) (turn b (window z k j)) := by
    induction k with
    | zero => cases b <;> rfl
    | succ k ih =>
      simp only [window, ih, d, linear, show j+k+1+1 = j+1+k+1 by omega]
  have preservation : ∀ (e : Bool) (u v : Bits),
      plus (turn e u) (turn e (turn e v)) = turn e (plus u (turn e v)) := by decide
  have ed : Eigen h b d := fun j => by
    rw [de, eig, eig]
    exact preservation _ _ _
  have stable : ∀ (e : Bool) (u v : Bits), plus (mix e u v) (turn e v) = plus v (turn e u) := by decide
  have hd (j : Nat) : d (j+1) = d j := by
    exact (congrArg (fun a => plus a (turn b (z (j+1)))) (local_recurrence per eig j)).trans (stable _ _ _)
  have cancel : ∀ u v : Bits, plus u v = zero → u = v := by decide
  exact cancel _ _ (constant_eigen_zero ed hd i)

def orbit (b : Bool) (u : Bits) : Nat → Bits
  | 0 => u
  | n+1 => turn b (orbit b u n)

private theorem reduce_period {α : Type} {z : Nat → α} {q : Nat} (per : Period z q) (i : Nat) :
    z i = z (i%q) := by
  have many (k j : Nat) : z (j+q*k) = z j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  calc z i = z (i%q+q*(i/q)) := congrArg z (Nat.mod_add_div i q).symm
       _ = z (i%q) := many _ _

private theorem orbit_three (b : Bool) (u : Bits) : Period (orbit b u) 3 := by
  have cycle : ∀ (e : Bool) (x : Bits), turn e (turn e (turn e x)) = x := by decide
  exact fun i => cycle _ _

private theorem orbit_zero (b : Bool) (i : Nat) : orbit b zero i = zero := by
  induction i with
  | zero => rfl
  | succ i ih => change turn b (orbit b zero i) = zero; rw [ih]; cases b <;> rfl

private theorem orbit_window (h : Nat) (b : Bool) (u : Bits) (hh : h%3 = 1) :
    Eigen h b (orbit b u) := by
  intro i
  have triple : ∀ (e : Bool) (a x : Bits),
      plus (plus (plus a x) (turn e x)) (turn e (turn e x)) = a := by decide
  have per : Period (fun k => window (orbit b u) k i) 3 := by
    intro k
    exact triple b _ (orbit b u (i+k+1))
  rw [reduce_period per h, hh]
  have zu : ∀ x : Bits, plus zero x = x := by decide
  exact zu _

/-- For a multiple of three, each of the four seeds gives a distinct vector.
For every other odd size, the zero seed is the only one. -/
theorem kernel_iff (h : Nat) (z : Nat → Bits) :
    Kernel h z ↔ z = orbit (phase h) (z 0) ∧ ((2*h+1)%3 = 0 ∨ z 0 = zero) := by
  rw [kernel_as_eigen]
  let b := phase h
  constructor
  · rintro ⟨per, eig⟩
    have hz : z = orbit b (z 0) := by
      funext i
      induction i with
      | zero => rfl
      | succ i ih => exact (advances per eig i).trans (congrArg (turn b) ih)
    refine ⟨hz, ?_⟩
    by_cases hm : (2*h+1)%3 = 0
    · exact Or.inl hm
    · right
      have hp := per 0
      simp only [Nat.zero_add] at hp
      have eq : orbit b (z 0) ((2*h+1)%3) = z 0 :=
        (reduce_period (orbit_three b (z 0)) _).symm.trans ((congrFun hz _).symm.trans hp)
      have rems : (2*h+1)%3 = 1 ∨ (2*h+1)%3 = 2 := by omega
      have nofix : ∀ (e : Bool) (x : Bits), turn e x = x ∨ turn e (turn e x) = x → x = zero := by decide
      apply nofix b
      rcases rems with h1 | h2
      · rw [h1] at eq
        exact Or.inl eq
      · rw [h2] at eq
        exact Or.inr eq
  · rintro ⟨hz, hm | hu⟩
    · let u := z 0
      have shift (i : Nat) : orbit b u (i+(2*h+1)) = orbit b u i := by
        rw [reduce_period (orbit_three b u) (i+(2*h+1)), reduce_period (orbit_three b u) i]
        congr 1
        omega
      exact (show z = orbit b u from hz) ▸ ⟨shift, orbit_window h b u (by omega)⟩
    · have hz0 : ∀ i, z i = zero := by
        intro i
        exact (congrFun hz i).trans ((congrArg (fun u => orbit b u i) hu).trans (orbit_zero b i))
      have w0 (k i : Nat) : window z k i = zero := by
        induction k with
        | zero => rfl
        | succ k ih => rw [window, ih, hz0]; rfl
      refine ⟨fun i => (hz0 _).trans (hz0 i).symm, fun i => ?_⟩
      rw [w0, hz0]
      cases phase h <;> rfl

/-- The permissible initial coordinates all occur. The vector with a given
initial coordinate is unique by kernel_iff. -/
theorem seed_realized (h : Nat) (u : Bits) :
    (∃ z, Kernel h z ∧ z 0 = u) ↔ (2*h+1)%3 = 0 ∨ u = zero := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ((kernel_iff h z).mp hz).2
  · intro hu
    exact ⟨orbit (phase h) u, (kernel_iff _ _).mpr ⟨rfl, hu⟩, rfl⟩

theorem kernel_zero {h : Nat} (hn : (2*h+1)%3 ≠ 0) {z : Nat → Bits}
    (hz : Kernel h z) (i : Nat) : z i = zero := by
  obtain ⟨vz, rem⟩ := (kernel_iff h z).mp hz
  have u := rem.resolve_left hn
  have v : z i = orbit (phase h) zero i := (congrFun vz i).trans (congrArg (fun x => orbit _ x i) u)
  exact v.trans (orbit_zero _ i)

/-- If off-diagonal entry (i,i+t) is set, it contributes both z(i+t) and
z(i), since the diagonal of A makes each binary row sum zero. -/
def row (edge : Nat → Nat → Bool) (z : Nat → Bits) (i : Nat) : Nat → Bits
  | 0 => zero
  | k+1 =>
    if edge i (k+1) then plus (row edge z i k) (plus (z i) (z (i+k+1)))
    else row edge z i k

def Monsky (n : Nat) (edge : Nat → Nat → Bool) (z : Nat → Bits) : Prop :=
  Period z n ∧ ∀ i, row edge z i (n-1) = turn false (z i)

theorem cyclic_rows {h : Nat} {edge : Nat → Nat → Bool}
    (cyclic : ∀ i t, 0 < t → t ≤ 2*h → edge i t = decide (t ≤ h)) (z : Nat → Bits) :
    Monsky (2*h+1) edge z ↔ Kernel h z := by
  have parity (k : Nat) : phase (k+1) = !(phase k) := by
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with e | e
    · simp [phase, e, show (k+1)%2 = 1 by omega]
    · simp [phase, e, show (k+1)%2 = 0 by omega]
  have toggle : ∀ (b : Bool) (x y v : Bits),
      plus (if b then plus x v else x) (plus v y) =
      (if !b then plus (plus x y) v else plus x y) := by decide
  have partialRow (k i : Nat) (hk : k ≤ h) : row edge z i k =
      if phase k then plus (window z k i) (z i) else window z k i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [row, cyclic i (k+1) (by omega) (by omega), if_pos (by simpa using hk),
        ih (by omega), window, parity]
      exact toggle _ _ _ _
  have tail (j i : Nat) (hj : j ≤ h) : row edge z i (h+j) = row edge z i h := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, row, cyclic i (h+j+1) (by omega) (by omega), if_neg (by simp; omega)]
      exact ih (by omega)
  have allRows (i : Nat) := (tail h i (Nat.le_refl _)).trans (partialRow h i (Nat.le_refl _))
  unfold Monsky Kernel
  simp only [show 2*h+1-1 = h+h by omega, allRows]

/-- An explicit ordering of the five prime factors of 1,590,699. -/
def fivePrimes (i : Fin 5) : Nat := #[3, 59, 11, 43, 19][i.val]'i.isLt

theorem five_factors :
    (fivePrimes 0 * fivePrimes 1 * fivePrimes 2 * fivePrimes 3 * fivePrimes 4 = 1590699) ∧
    (∀ i : Fin 5, fivePrimes i % 8 = 3 ∧ 1 < fivePrimes i ∧
      ∀ k : Fin (fivePrimes i), 2 ≤ k.val → fivePrimes i % k.val ≠ 0) ∧
    (∀ i j : Fin 5, i ≠ j → fivePrimes i ≠ fivePrimes j) := by decide

theorem progression_modulus :
    3*59*11*43 = 83721 ∧ 8*83721 = 669768 ∧ Nat.gcd 19 669768 = 1 := by decide

/-- These residues fix the four symbols with q in the numerator. For prime
q the opposite symbols have the complementary values by quadratic reciprocity. -/
theorem progression_residues (q : Nat) (hq : q%669768 = 19) :
    q%8 = 3 ∧ q%3 = 19%3 ∧ q%59 = 19%59 ∧ q%11 = 19%11 ∧ q%43 = 19%43 := by
  have eq := Nat.mod_add_div q 669768
  omega

/-- Direct enumeration of square residues certifies all twenty directed edges. -/
theorem five_edges : ∀ i j : Fin 5, i ≠ j →
    ((¬ ∃ x : Fin (fivePrimes i), x.val^2 % fivePrimes i = fivePrimes j % fivePrimes i) ↔
      1 ≤ (j.val+5-i.val)%5 ∧ (j.val+5-i.val)%5 ≤ 2) := by decide

def primeAt (i : Nat) : Nat := fivePrimes ⟨i%5, by omega⟩

def nonresidue (p q : Nat) : Bool := decide (¬ ∃ x : Fin p, x.val^2 % p = q % p)
def nonresidueEdge (p : Nat → Nat) (i t : Nat) : Bool := nonresidue (p i) (p (i+t))

theorem five_cyclic (i t : Nat) (ht : 0 < t) (hle : t ≤ 4) :
    nonresidueEdge primeAt i t = decide (t ≤ 2) := by
  have cert : ∀ i t : Fin 5, 0 < t.val →
      nonresidueEdge primeAt i.val t.val = decide (t.val ≤ 2) := by decide
  have c := cert ⟨i%5, by omega⟩ ⟨t, by omega⟩ ht
  have hi : primeAt (i%5) = primeAt i := congrArg fivePrimes (Fin.ext (Nat.mod_mod _ _))
  have hj : primeAt (i%5+t) = primeAt (i+t) := congrArg fivePrimes (Fin.ext (Nat.mod_add_mod _ _ _))
  simpa only [Fin.val_mk, nonresidueEdge, hi, hj] using c

/-- The concrete matrix uses the actual quadratic residue symbols. -/
theorem five_kernel {z : Nat → Bits} (hz : Monsky 5 (nonresidueEdge primeAt) z)
    (i : Nat) : z i = zero :=
  kernel_zero (by decide) ((cyclic_rows (h := 2) five_cyclic z).mp hz) i

end BSDCyclicMonsky
