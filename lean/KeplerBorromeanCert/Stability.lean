-- Copyright (c) 2026 Keven Crick
-- SPDX-License-Identifier: Apache-2.0
/-!
Algebra behind the instability certificates and the ring dispersion law. Integers stand for rationals after
clearing denominators.
-/
namespace KeplerBorromeanCert

theorem sq_le_imp_le {x D : Int} (hD : 0 ≤ D) (h : x * x ≤ D * D) : x ≤ D := by
  by_cases a : x ≤ D
  · exact a
  · have b : D + 1 ≤ x := by omega
    have c : (D + 1) * (D + 1) ≤ x * x := Int.mul_le_mul b b (by omega) (by omega)
    have e : (D + 1) * (D + 1) = D * D + D + D + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    omega

/-- Sum of real parts. -/
def reSum : List (Int × Int) → Int
  | [] => 0
  | z :: l => z.1 + reSum l

/-- If all multipliers `(re, im) / D` lie on the unit circle, the trace is at most their number. -/
theorem trace_le_of_unit_circle {D : Int} (hD : 0 ≤ D) (l : List (Int × Int))
    (h : ∀ z ∈ l, z.1 * z.1 + z.2 * z.2 = D * D) : reSum l ≤ (l.length : Int) * D := by
  induction l with
  | nil => simp [reSum]
  | cons z l ih =>
    have h1 := h z (List.mem_cons_self ..)
    have h2 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h3 : 0 ≤ z.2 * z.2 := by
      cases Int.le_total 0 z.2 with
      | inl p => exact Int.mul_nonneg p p
      | inr p => exact Int.mul_nonneg_of_nonpos_of_nonpos p p
    have h4 : z.1 ≤ D := sq_le_imp_le hD (by omega)
    have h5 : (((z :: l).length : Nat) : Int) * D = (l.length : Int) * D + D := by
      rw [List.length_cons, Int.natCast_add, Int.add_mul]; omega
    rw [h5]
    show z.1 + reSum l ≤ _
    omega

/-- The list with all real parts negated. -/
def flip : List (Int × Int) → List (Int × Int)
  | [] => []
  | z :: l => (-z.1, z.2) :: flip l

theorem reSum_flip (l : List (Int × Int)) : reSum (flip l) = -reSum l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    show -z.1 + reSum (flip l) = -(z.1 + reSum l)
    omega

theorem length_flip (l : List (Int × Int)) : (flip l).length = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    show (flip l).length + 1 = l.length + 1
    omega

theorem flip_unit {D : Int} (l : List (Int × Int))
    (h : ∀ z ∈ l, z.1 * z.1 + z.2 * z.2 = D * D) : ∀ z ∈ flip l, z.1 * z.1 + z.2 * z.2 = D * D := by
  induction l with
  | nil => intro z hz; exact absurd hz (List.not_mem_nil)
  | cons w l ih =>
    intro z hz
    cases List.mem_cons.mp hz with
    | inl e =>
      subst e
      have := h w (List.mem_cons_self ..)
      show -w.1 * -w.1 + w.2 * w.2 = D * D
      rw [Int.neg_mul_neg]
      exact this
    | inr e => exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) z e

/-- The lower half of the trace bound. -/
theorem neg_trace_le_of_unit_circle {D : Int} (hD : 0 ≤ D) (l : List (Int × Int))
    (h : ∀ z ∈ l, z.1 * z.1 + z.2 * z.2 = D * D) : -((l.length : Int) * D) ≤ reSum l := by
  have a := trace_le_of_unit_circle hD (flip l) (flip_unit l h)
  rw [reSum_flip, length_flip] at a
  omega

/-- The certificate used for the ladder: `|trace|` above the dimension puts a multiplier off the unit circle. -/
theorem trace_test {D : Int} (hD : 0 ≤ D) (l : List (Int × Int))
    (h : (l.length : Int) * D < reSum l ∨ reSum l < -((l.length : Int) * D)) :
    ∃ z ∈ l, z.1 * z.1 + z.2 * z.2 ≠ D * D := by
  apply Classical.byContradiction
  intro hn
  have hu : ∀ z ∈ l, z.1 * z.1 + z.2 * z.2 = D * D := by
    intro z hz
    apply Classical.byContradiction
    intro hz2
    exact hn ⟨z, hz, hz2⟩
  have a := trace_le_of_unit_circle hD l hu
  have b := neg_trace_le_of_unit_circle hD l hu
  omega

/-- Alternating displacement of a chain with pair weights `w`: neighbours at odd distance count twice each side. -/
def stagger (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => stagger w n + (if n % 2 = 0 then 4 * w n else 0)

/-- Every further neighbour adds to the alternating tidal rate; the nearest pair alone gives `4 w 0`. -/
theorem stagger_ge_nearest (w : Nat → Int) (hw : ∀ i, 0 ≤ w i) (n : Nat) : 4 * w 0 ≤ stagger w (n + 1) := by
  induction n with
  | zero => simp [stagger]
  | succ n ih =>
    have h := hw (n + 1)
    show 4 * w 0 ≤ stagger w (n + 1) + (if (n + 1) % 2 = 0 then 4 * w (n + 1) else 0)
    by_cases a : (n + 1) % 2 = 0
    · rw [ite_eq_left a]; omega
    · rw [ite_eq_right a]; omega

/-!
Alternating in-plane mode of a circular ring round a dominant centre, turning rate^2 `o`, radial tidal rate^2 `s`.
In the rotating frame the radial stiffness is `3 o - s` (centrifugal `o`, centre `2 o`, ring `-s`), the tangential
stiffness is `2 s` (centrifugal and centre cancel), and the Coriolis coupling is `2 sqrt o`. With `x = lambda^2`:
`x^2 + (o - s) x + 2 s (3 o - s) = 0`. The mode is oscillatory exactly when both roots are real and not positive.
-/
def dispersion (o s x : Int) : Int := x * x + (o - s) * x + 2 * s * (3 * o - s)

/-- Discriminant of the dispersion polynomial. -/
def disc (o s : Int) : Int := (o - s) * (o - s) - 4 * (2 * s * (3 * o - s))

/-- Completing the square links the polynomial and the discriminant. -/
theorem complete_square (o s x : Int) :
    4 * dispersion o s x = (2 * x + (o - s)) * (2 * x + (o - s)) - disc o s := by
  unfold dispersion disc
  generalize o - s = b
  generalize 2 * s * (3 * o - s) = c
  have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
    rw [Int.mul_assoc 2 x (2 * x), Int.mul_left_comm x 2 x]
    omega
  have h2 : 2 * x * b = 2 * (b * x) := by rw [Int.mul_assoc, Int.mul_comm x b]
  have h3 : b * (2 * x) = 2 * (b * x) := Int.mul_left_comm b 2 x
  have e : (2 * x + b) * (2 * x + b) = 4 * (x * x) + 4 * (b * x) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3]
    omega
  omega

theorem disc_eq (o s : Int) : disc o s = 9 * (s * s) - 26 * (o * s) + o * o := by
  unfold disc
  have e1 : (o - s) * (o - s) = o * o - o * s - (o * s - s * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s o]
  have e2 : 2 * s * (3 * o - s) = 6 * (o * s) - 2 * (s * s) := by
    rw [Int.mul_sub, Int.mul_assoc 2 s (3 * o), Int.mul_left_comm s 3 o, Int.mul_comm s o, Int.mul_assoc 2 s s]
    omega
  omega

/-- The sharp classical form: the discriminant is `(o - 13 s)^2 - 160 s^2`, zero at `o = (13 + 4 sqrt 10) s`
and at `o = (13 - 4 sqrt 10) s`, which is below `s`. -/
theorem disc_maxwell (o s : Int) : disc o s = (o - 13 * s) * (o - 13 * s) - 160 * (s * s) := by
  rw [disc_eq]
  have e : (o - 13 * s) * (o - 13 * s) = o * o - 13 * (o * s) - (13 * (o * s) - 169 * (s * s)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_left_comm o 13 s, Int.mul_assoc 13 s o, Int.mul_comm s o,
      Int.mul_assoc 13 s (13 * s), Int.mul_left_comm s 13 s]
    omega
  omega

/-- Two real roots, not positive, give the two inequalities used below. -/
theorem roots_imp {o s x y : Int} (hsum : x + y = s - o) (hprod : x * y = 2 * s * (3 * o - s))
    (hx : x ≤ 0) (hy : y ≤ 0) : s ≤ o ∧ 0 ≤ disc o s := by
  refine ⟨by omega, ?_⟩
  unfold disc
  have e : (o - s) * (o - s) - 4 * (x * y) = (x - y) * (x - y) := by
    have h : o - s = -(x + y) := by omega
    rw [h, Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
    omega
  rw [← hprod, e]
  cases Int.le_total 0 (x - y) with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- An oscillatory alternating mode needs a turning rate^2 of at least 25 times the tidal rate^2
(the sharp factor is `13 + 4 sqrt 10 = 25.649...`). -/
theorem stable_ring_turns_fast {o s : Int} (hs : 0 < s) (h : s ≤ o) (hd : 0 ≤ disc o s) : 25 * s ≤ o := by
  apply Classical.byContradiction
  intro hn
  have a : 0 ≤ (o - s) * (25 * s - o) := Int.mul_nonneg (by omega) (by omega)
  have e : (o - s) * (25 * s - o) = 25 * (o * s) - o * o - (25 * (s * s) - o * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_left_comm o 25 s, Int.mul_left_comm s 25 s, Int.mul_comm s o]
  have p : 0 < s * s := Int.mul_pos hs hs
  rw [disc_eq] at hd
  omega

/-- The factor 25 cannot be raised to 26: `s = 100`, `o = 2570 < 26 s` has a nonnegative discriminant. -/
theorem factor_nearly_sharp : 0 ≤ disc 2570 100 ∧ (2570 : Int) < 26 * 100 ∧ (100 : Int) ≤ 2570 := by decide

/-- Mass-ratio law. `L` is the cube of a length. If the tidal rate^2 satisfies `m k^3 <= s L`, the turning rate^2
satisfies `o L <= C (total mass)`, the total mass is at most that of `3 k` bodies of mass `R m`, and the ring meets the
stability inequality `25 s <= o`, then `25 k^2 <= 3 C R`. For rings held by their own gravity `C` grows like `log k`,
so the mass ratio `R` must grow at least like `k^2 / log k`. -/
theorem mass_ratio_law {m k R C L s o M : Int} (hm : 0 < m) (hk : 0 < k) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h1 : m * k * (k * k) ≤ s * L) (h2 : o * L ≤ C * M) (h3 : M ≤ m * k * (3 * R)) (h4 : 25 * s ≤ o) :
    25 * (k * k) ≤ C * (3 * R) := by
  have a : 25 * s * L ≤ o * L := Int.mul_le_mul_of_nonneg_right h4 hL
  have a2 : 25 * s * L = 25 * (s * L) := Int.mul_assoc 25 s L
  have b : C * M ≤ C * (m * k * (3 * R)) := Int.mul_le_mul_of_nonneg_left h3 hC
  have e : C * (m * k * (3 * R)) = m * k * (C * (3 * R)) := Int.mul_left_comm _ _ _
  have g : m * k * (25 * (k * k)) = 25 * (m * k * (k * k)) := Int.mul_left_comm _ _ _
  have f : m * k * (25 * (k * k)) ≤ m * k * (C * (3 * R)) := by omega
  exact Int.le_of_mul_le_mul_left f (Int.mul_pos hm hk)

end KeplerBorromeanCert
