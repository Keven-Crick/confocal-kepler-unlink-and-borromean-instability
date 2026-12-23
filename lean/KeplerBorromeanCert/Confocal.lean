-- Copyright (c) 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
/-!
Ellipses with one common focus `O`. Ellipse `i` has semi-latus rectum `p i > 0` and
`1 / r_i(u) = (1 + e_i . u) / p_i` in the direction `u`. Two planes through `O` meet in a line; on its
two rays the ellipses `i`, `j` have reciprocal radii `(D + c) / (D p)` and `(D - c) / (D p)`, where
`c / D` is the component of the eccentricity vector along the line and `|c| < D`.
All data are integers, which covers every rational configuration after clearing denominators.
-/
namespace KeplerBorromeanCert

/-- Ellipse 1 (`p`, `c`) is nearer to the focus than ellipse 2 (`q`, `d`) on the ray `+u`. -/
def NearerPlus (D p q c d : Int) : Prop := (D + d) * p < (D + c) * q

/-- The same on the opposite ray. -/
def NearerMinus (D p q c d : Int) : Prop := (D - d) * p < (D - c) * q

/-- Ellipse 1 lies inside ellipse 2 at both common nodes. -/
def Inside (D p q c d : Int) : Prop := NearerPlus D p q c d ∧ NearerMinus D p q c d

/-- Lying inside at both nodes forces the smaller semi-latus rectum. The eccentricities cancel. -/
theorem inside_imp_lt {D p q c d : Int} (hD : 0 < D) (h : Inside D p q c d) : p < q := by
  have h1 := h.1
  have h2 := h.2
  unfold NearerPlus at h1
  unfold NearerMinus at h2
  rw [Int.add_mul, Int.add_mul] at h1
  rw [Int.sub_mul, Int.sub_mul] at h2
  have h3 : D * p < D * q := by omega
  exact Int.lt_of_mul_lt_mul_left h3 (Int.le_of_lt hD)

/-- A family of confocal ellipses: `c i j / D` is the component of `e_i` on the node line of `i`, `j`. -/
structure Family where
  D : Int
  hD : 0 < D
  p : Nat → Int
  hp : ∀ i, 0 < p i
  c : Nat → Nat → Int
  hc : ∀ i j, -D < c i j ∧ c i j < D

/-- `i` lies inside `j`. -/
def Family.In (F : Family) (i j : Nat) : Prop := Inside F.D (F.p i) (F.p j) (F.c i j) (F.c j i)

/-- Chains `i` inside ... inside `j` of any positive length. -/
inductive Family.Chain (F : Family) : Nat → Nat → Prop
  | one {i j : Nat} : F.In i j → Family.Chain F i j
  | cons {i j k : Nat} : F.In i j → Family.Chain F j k → Family.Chain F i k

theorem Family.In.lt {F : Family} {i j : Nat} (h : F.In i j) : F.p i < F.p j :=
  inside_imp_lt F.hD h

theorem Family.Chain.lt {F : Family} {i j : Nat} (h : F.Chain i j) : F.p i < F.p j := by
  induction h with
  | one h => exact h.lt
  | cons h _ ih => exact Int.lt_trans h.lt ih

/-- No cyclic nesting of any length. -/
theorem no_cyclic_nesting (F : Family) (i : Nat) : ¬ F.Chain i i :=
  fun h => Int.lt_irrefl _ h.lt

/-- The nesting pattern of the Borromean rings, in either orientation, is impossible. -/
theorem no_borromean_pattern (F : Family) (i j k : Nat) :
    ¬ (F.In i j ∧ F.In j k ∧ F.In k i) ∧ ¬ (F.In j i ∧ F.In k j ∧ F.In i k) :=
  ⟨fun h => no_cyclic_nesting F i (.cons h.1 (.cons h.2.1 (.one h.2.2))),
   fun h => no_cyclic_nesting F i (.cons h.2.2 (.cons h.2.1 (.one h.1)))⟩

/-- Signed count of the two node points of ellipse 1 inside the disk of ellipse 2. -/
def linkCount (D p q c d : Int) : Int :=
  (if (D + d) * p < (D + c) * q then 1 else 0) - (if (D - d) * p < (D - c) * q then 1 else 0)

/-- Disjoint at both nodes and linking count zero: one ellipse lies inside the other. -/
theorem unlinked_imp_nested {D p q c d : Int}
    (h1 : (D + d) * p ≠ (D + c) * q) (h2 : (D - d) * p ≠ (D - c) * q)
    (h : linkCount D p q c d = 0) : Inside D p q c d ∨ Inside D q p d c := by
  unfold linkCount at h
  unfold Inside NearerPlus NearerMinus
  by_cases a : (D + d) * p < (D + c) * q
  · by_cases b : (D - d) * p < (D - c) * q
    · exact Or.inl ⟨a, b⟩
    · rw [ite_eq_left a, ite_eq_right b] at h
      exact absurd h (by decide)
  · by_cases b : (D - d) * p < (D - c) * q
    · rw [ite_eq_right a, ite_eq_left b] at h
      exact absurd h (by decide)
    · exact Or.inr ⟨by omega, by omega⟩

/-- All pairs disjoint with linking count zero. -/
def Family.PairwiseUnlinked (F : Family) : Prop := ∀ i j, i ≠ j →
  (F.D + F.c j i) * F.p i ≠ (F.D + F.c i j) * F.p j ∧
  (F.D - F.c j i) * F.p i ≠ (F.D - F.c i j) * F.p j ∧
  linkCount F.D (F.p i) (F.p j) (F.c i j) (F.c j i) = 0

/-- In a pairwise unlinked family nesting is the strict order of the semi-latera recta. -/
theorem nested_iff_lt (F : Family) (h : F.PairwiseUnlinked) {i j : Nat} (hij : i ≠ j) :
    F.In i j ↔ F.p i < F.p j := by
  constructor
  · exact fun a => a.lt
  · intro a
    cases unlinked_imp_nested (h i j hij).1 (h i j hij).2.1 (h i j hij).2.2 with
    | inl b => exact b
    | inr b => exact absurd (inside_imp_lt F.hD b) (Int.not_lt.mpr (Int.le_of_lt a))

/-- Hence the semi-latera recta are pairwise different. -/
theorem latus_injective (F : Family) (h : F.PairwiseUnlinked) {i j : Nat} (hij : i ≠ j) :
    F.p i ≠ F.p j := by
  intro e
  cases unlinked_imp_nested (h i j hij).1 (h i j hij).2.1 (h i j hij).2.2 with
  | inl b => exact Int.ne_of_lt (inside_imp_lt F.hD b) e
  | inr b => exact Int.ne_of_lt (inside_imp_lt F.hD b) e.symm

/-- Shrinking the inner ellipse at least as much as the outer one keeps it inside. Applied with factors that
separate all sizes, this moves a pairwise unlinked family into disjoint shells without any crossing. -/
theorem shrink_keeps_inside {D p q c d a b : Int} (hq : 0 < q) (hc : -D < c ∧ c < D)
    (ha : 0 < a) (hab : a ≤ b) (h : Inside D p q c d) : Inside D (a * p) (b * q) c d := by
  have key : ∀ x y : Int, 0 < y → x * p < y * q → x * (a * p) < y * (b * q) := by
    intro x y hy hxy
    have e1 : x * (a * p) = a * (x * p) := Int.mul_left_comm x a p
    have e2 : y * (b * q) = b * (y * q) := Int.mul_left_comm y b q
    rw [e1, e2]
    exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_left hxy ha)
      (Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos hy hq)))
  exact ⟨key _ _ (by omega) h.1, key _ _ (by omega) h.2⟩

/-- Weak nesting (touching allowed). -/
def WeakInside (D p q c d : Int) : Prop := (D + d) * p ≤ (D + c) * q ∧ (D - d) * p ≤ (D - c) * q

theorem weak_imp_le {D p q c d : Int} (hD : 0 < D) (h : WeakInside D p q c d) : p ≤ q := by
  have h1 := h.1
  have h2 := h.2
  rw [Int.add_mul, Int.add_mul] at h1
  rw [Int.sub_mul, Int.sub_mul] at h2
  have h3 : D * p ≤ D * q := by omega
  exact Int.le_of_mul_le_mul_left h3 hD

theorem weak_equal {D p c d : Int} (hp : 0 < p) (h : WeakInside D p p c d) : c = d := by
  have h1 := Int.le_of_mul_le_mul_right h.1 hp
  have h2 := Int.le_of_mul_le_mul_right h.2 hp
  omega

/-- Rigidity of limits: if a cyclic nesting survives in the limit, all three ellipses have the same
semi-latus rectum and all six node points are common points. -/
theorem cyclic_limit_is_tangent {D p q r a b c d e f : Int} (hD : 0 < D) (hp : 0 < p)
    (h1 : WeakInside D p q a b) (h2 : WeakInside D q r c d) (h3 : WeakInside D r p e f) :
    p = q ∧ q = r ∧ a = b ∧ c = d ∧ e = f := by
  have i1 := weak_imp_le hD h1
  have i2 := weak_imp_le hD h2
  have i3 := weak_imp_le hD h3
  have e1 : q = p := by omega
  have e2 : r = p := by omega
  subst e1
  subst e2
  exact ⟨rfl, rfl, weak_equal hp h1, weak_equal hp h2, weak_equal hp h3⟩

/-- First order in the ring masses. Three orthogonal circular rings of masses `m1 m2 m3` round a central mass:
`c` is the radial response to the ring's own mass, `a` the response at the node with the perturbing ring, `b` the
response at the other node. If these are the same for all three pairs, the cyclic gaps add up to zero. -/
theorem first_order_gaps_cancel (m1 m2 m3 a b c : Int) :
    ((m1 * c + m2 * a + m3 * b) - (m2 * c + m1 * a + m3 * b))
      + ((m2 * c + m3 * a + m1 * b) - (m3 * c + m2 * a + m1 * b))
      + ((m3 * c + m1 * a + m2 * b) - (m1 * c + m3 * a + m2 * b)) = 0 := by omega

theorem no_first_order_borromean {x y z : Int} (h : x + y + z = 0) :
    ¬ (0 < x ∧ 0 < y ∧ 0 < z) ∧ ¬ (x < 0 ∧ y < 0 ∧ z < 0) := by omega

/-- Point `v` lies on the ellipse `x^2/4 + y^2 = 1` of the plane spanned by the axes `i` and `i + 1`, with its
centre at the origin. -/
def OnCentred (i : Fin 3) (v : Fin 3 → Int) : Prop :=
  v i * v i + 4 * (v (i + 1) * v (i + 1)) = 4 ∧ v (i + 2) = 0

/-- `t` times the unit vector of axis `j`. -/
def onAxis (j : Fin 3) (t : Int) : Fin 3 → Int := fun a => if a = j then t else 0

/-- Control: ellipses with a common centre do realise the cyclic pattern. On both rays of the shared axis `i + 1`,
ellipse `i` passes at distance 1 and ellipse `i + 1` at distance 2, for `i = 0, 1, 2`. So the obstruction comes from
the common focus. -/
theorem common_centre_is_cyclic : ∀ i : Fin 3,
    OnCentred i (onAxis (i + 1) 1) ∧ OnCentred i (onAxis (i + 1) (-1)) ∧
    OnCentred (i + 1) (onAxis (i + 1) 2) ∧ OnCentred (i + 1) (onAxis (i + 1) (-2)) := by
  unfold OnCentred onAxis
  decide

/-- Control: linked pairs exist, so the hypothesis of zero linking is needed. -/
theorem linked_pair_exists : linkCount 10 9 9 5 (-5) = 1 := by decide

/-- Control: nested families of any size exist, so the hypotheses are satisfiable. -/
theorem nested_family_exists : ∃ F : Family, ∀ i j, i < j → F.In i j := by
  refine ⟨⟨1, by decide, fun i => (i : Int) + 1, fun i => (by omega : (0 : Int) < (i : Int) + 1), fun _ _ => 0,
    fun _ _ => (by decide : (-1 : Int) < 0 ∧ (0 : Int) < 1)⟩, ?_⟩
  intro i j h
  constructor
  · show (1 + 0) * ((i : Int) + 1) < (1 + 0) * ((j : Int) + 1)
    omega
  · show (1 - 0) * ((i : Int) + 1) < (1 - 0) * ((j : Int) + 1)
    omega

end KeplerBorromeanCert
