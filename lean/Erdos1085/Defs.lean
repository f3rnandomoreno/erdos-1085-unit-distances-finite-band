/-
Erdős 1085 · definitions and pair counts.

`unitDistNum` is copied from Formal Conjectures
(`FormalConjecturesForMathlib/Geometry/Metric.lean`, revision
`1888ddd409b7063999cf825847611f92f786f481`), and `f` from
`FormalConjectures/ErdosProblems/1085.lean`:

  Copyright 2025 The Formal Conjectures Authors.
  Licensed under the Apache License, Version 2.0
  (https://www.apache.org/licenses/LICENSE-2.0).

Changes: the implicit variables of `unitDistNum` are written out, and in `f` the notation `ℝ^ d`,
which stands for `EuclideanSpace ℝ (Fin d)` in that project, is unfolded.
-/
import Mathlib

open scoped Finset

namespace Erdos1085

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
(Copied from Formal Conjectures.) -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` points in
`ℝ^d` make. (Copied from Formal Conjectures, Erdős 1085.) -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (EuclideanSpace ℝ (Fin d))) (_ : s.card = n), unitDistNum s

open Classical in
/-- The number of (unordered) pairs of **distinct** elements of `V` that are not orthogonal. -/
noncomputable def nonOrthNum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Finset E) : ℕ :=
  #{p ∈ V.sym2 | ¬ p.IsDiag ∧ inner ℝ p.out.1 p.out.2 ≠ 0}

section Counting

variable {α : Type*}

open Classical in
/-- Ordered pairs `(v, w)` of distinct elements of `V` with `R v w`: twice the number of edges.
Written as a sum of degrees. -/
noncomputable def dnum (R : α → α → Prop) (V : Finset α) : ℕ :=
  ∑ v ∈ V, #{w ∈ V | w ≠ v ∧ R v w}

open Classical in
lemma dnum_eq_card (R : α → α → Prop) (V : Finset α) :
    dnum R V = #{p ∈ V.offDiag | R p.1 p.2} := by
  unfold dnum
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_offDiag] at h ⊢
    exact ⟨⟨h.1, h.2.1, h.2.2.1.symm⟩, h.2.2.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, e⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_offDiag] at h
    exact ⟨⟨a, b⟩, by simp [h.1.1, h.1.2.1, h.2, h.1.2.2.symm], rfl⟩

open Classical in
/-- Every unordered pair is counted twice. -/
lemma two_mul_card_sym2 (q : Sym2 α → Prop) (V : Finset α) :
    2 * #{p ∈ V.sym2 | ¬ p.IsDiag ∧ q p} = #{p ∈ V.offDiag | q s(p.1, p.2)} := by
  have hmaps : ∀ p ∈ ({p ∈ V.offDiag | q s(p.1, p.2)} : Finset (α × α)),
      s(p.1, p.2) ∈ ({p ∈ V.sym2 | ¬ p.IsDiag ∧ q p} : Finset (Sym2 α)) := by
    rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_offDiag] at h
    simp [h.1.1, h.1.2.1, h.1.2.2, h.2]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => s(p.1, p.2)) hmaps]
  rw [Finset.sum_congr rfl (g := fun _ => 2)]
  · simp [mul_comm]
  · intro z hz
    induction z using Sym2.ind with
    | _ a b =>
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at hz
    obtain ⟨⟨ha, hb⟩, hab, hq⟩ := hz
    have : ({p ∈ ({p ∈ V.offDiag | q s(p.1, p.2)} : Finset (α × α)) | s(p.1, p.2) = s(a, b)}
        : Finset (α × α)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb, hab⟩, hq⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha, fun h => hab h.symm⟩, by rwa [Sym2.eq_swap]⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [this, Finset.card_pair]
    intro h
    exact hab (Prod.mk.inj h).1

lemma mk_out (p : Sym2 α) : s(p.out.1, p.out.2) = p := by
  have : Quot.mk _ p.out = p := Quot.out_eq p
  exact this

/-- `2 · nonOrthNum V` is the degree sum of the nonorthogonality graph. -/
lemma two_mul_nonOrthNum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Finset E) : 2 * nonOrthNum V = dnum (fun v w : E => inner ℝ v w ≠ 0) V := by
  classical
  let q : Sym2 E → Prop := Sym2.lift ⟨fun v w => inner ℝ v w ≠ 0, fun v w => by
    simp [real_inner_comm]⟩
  have hq : ∀ p : Sym2 E, inner ℝ p.out.1 p.out.2 ≠ 0 ↔ q p := by
    intro p
    conv_rhs => rw [← mk_out p]
    rfl
  rw [dnum_eq_card]
  unfold nonOrthNum
  have := two_mul_card_sym2 q V
  simp only [hq]
  convert this using 2
  ext p
  simp only [Finset.mem_filter]
  exact Iff.rfl

/-- `2 · unitDistNum s` counts the ordered pairs at distance one. -/
lemma two_mul_unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) :
    2 * unitDistNum s = dnum (fun v w : X => dist v w = 1) s := by
  classical
  let q : Sym2 X → Prop := Sym2.lift ⟨fun v w => dist v w = 1, fun v w => by
    simp [dist_comm]⟩
  have hq : ∀ p : Sym2 X, dist p.out.1 p.out.2 = 1 ↔ q p := by
    intro p
    conv_rhs => rw [← mk_out p]
    rfl
  have hq' : ∀ p : Sym2 X, q p ↔ ¬ p.IsDiag ∧ q p := by
    intro p
    induction p using Sym2.ind with
    | _ a b =>
    constructor
    · intro h
      refine ⟨fun hd => ?_, h⟩
      have hd : a = b := by simpa using hd
      have h : dist a b = 1 := h
      simp [hd] at h
    · exact fun h => h.2
  rw [dnum_eq_card]
  unfold unitDistNum
  have := two_mul_card_sym2 q s
  simp only [← hq'] at this
  simp only [hq]
  convert this using 2
  ext p
  simp only [Finset.mem_filter]
  exact Iff.rfl

/-- Pairs at distance one plus pairs at distance other than one: all pairs. -/
lemma dnum_add_dnum_not (R : α → α → Prop) (V : Finset α) :
    dnum R V + dnum (fun v w => ¬ R v w) V = 2 * (#V).choose 2 := by
  classical
  rw [dnum_eq_card, dnum_eq_card, Finset.card_filter_add_card_filter_not, Finset.offDiag_card,
    Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, Nat.mul_sub_one]

lemma dnum_congr {R R' : α → α → Prop} {V : Finset α}
    (h : ∀ v ∈ V, ∀ w ∈ V, w ≠ v → (R v w ↔ R' v w)) : dnum R V = dnum R' V := by
  classical
  unfold dnum
  refine Finset.sum_congr rfl fun v hv => congrArg _ (Finset.filter_congr fun w hw => ?_)
  constructor
  · exact fun ⟨h1, h2⟩ => ⟨h1, (h v hv w hw h1).1 h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, (h v hv w hw h1).2 h2⟩

/-- Invariance under injective maps. -/
lemma dnum_image {β : Type*} [DecidableEq β] {R : α → α → Prop} {R' : β → β → Prop}
    {V : Finset α} {g : α → β}
    (hg : Set.InjOn g V) (h : ∀ v ∈ V, ∀ w ∈ V, w ≠ v → (R v w ↔ R' (g v) (g w))) :
    dnum R' (V.image g) = dnum R V := by
  obtain rfl : ‹DecidableEq β› = Classical.decEq β := Subsingleton.elim _ _
  classical
  unfold dnum
  rw [Finset.sum_image hg]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.filter_image, Finset.card_image_of_injOn (hg.mono fun x hx => (Finset.mem_filter.1 hx).1)]
  refine congrArg _ (Finset.filter_congr fun w hw => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    have : w ≠ v := fun e => h1 (e ▸ rfl)
    exact ⟨this, (h v hv w hw this).2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (hg hw hv e), (h v hv w hw h1).1 h2⟩

end Counting

end Erdos1085
