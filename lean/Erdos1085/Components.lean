/-
Erdős 1085 · Lemma 3 of the paper (`comp`), on the kernel of a symmetric matrix with ones on the
diagonal and entries smaller than one off it.

We work with *closed* vertex sets `U` (no edges leaving them). A minimal closed set is a connected
component. Kernel vectors are used directly instead of eigenvalues: if `S` is a vertex cover of
`U`, a kernel vector supported on `U` is determined by its coordinates in `S`.
-/
import Mathlib

open scoped Finset
open Module (finrank)

namespace Erdos1085

section Covering

variable {ι : Type*}

/-- `U` has no edges leaving it. -/
def Closed (R : ι → ι → Prop) (U : Finset ι) : Prop := ∀ i ∈ U, ∀ j, R i j → j ∈ U

/-- `U` is a connected component: closed, with no nonempty proper closed subset. -/
def IsComp (R : ι → ι → Prop) (U : Finset ι) : Prop :=
  Closed R U ∧ ∀ C ⊆ U, C.Nonempty → Closed R C → C = U

open Classical in
/-- Ordered pairs of adjacent vertices of `U`: twice the number of edges. -/
noncomputable def deg2 (R : ι → ι → Prop) (U : Finset ι) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ U, if R i j then 1 else 0

open Classical in
/-- An orientation of the edges: `o i j = 1` if the edge goes from `i` to `j`. -/
def IsOr (R : ι → ι → Prop) (o : ι → ι → ℕ) : Prop :=
  ∀ i j, o i j + o j i = if R i j then 1 else 0

lemma exists_isOr [Fintype ι] {R : ι → ι → Prop} (hs : ∀ i j, R i j → R j i) (hi : ∀ i, ¬ R i i) :
    ∃ o, IsOr R o := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨fun i j => if R i j ∧ e i < e j then 1 else 0, fun i j => ?_⟩
  by_cases h : R i j
  · have h' := hs i j h
    have hne : e i ≠ e j := fun he => hi i (by
      have := e.injective he
      rwa [← this] at h)
    rcases lt_or_gt_of_ne hne with hl | hl
    · simp [h, h', hl, hl.le]
    · simp [h, h', hl, hl.le]
  · have h' : ¬ R j i := fun h' => h (hs j i h')
    simp [h, h']

/-- In-degree of `v`, counting only vertices of `U`. -/
def indeg (U : Finset ι) (o : ι → ι → ℕ) (v : ι) : ℕ := ∑ i ∈ U, o i v

open Classical in
/-- Reversing an edge changes the parity of the in-degree at both of its ends. -/
lemma flip_edge {R : ι → ι → Prop} (hs : ∀ i j, R i j → R j i) (hi : ∀ i, ¬ R i i)
    {U : Finset ι} {u v : ι}
    (hu : u ∈ U) (hv : v ∈ U) (huv : R u v) {o : ι → ι → ℕ} (ho : IsOr R o) :
    ∃ o', IsOr R o' ∧ ∀ w, (indeg U o' w : ZMod 2)
      = indeg U o w + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  have hne : u ≠ v := fun e => hi u (by rwa [← e] at huv)
  refine ⟨fun i j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then o j i else o i j, ?_, ?_⟩
  · intro i j
    have h1 := ho i j
    have h2 := ho j i
    have h3 : (if R i j then 1 else 0) = (if R j i then 1 else 0 : ℕ) := by
      by_cases h : R i j
      · simp [h, hs i j h]
      · have h' : ¬ R j i := fun h' => h (hs j i h')
        simp [h, h']
    dsimp only
    by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · have h' : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by tauto
      rw [ite_eq_left h, ite_eq_left h', h2, h3]
    · have h' : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by tauto
      rw [ite_eq_right h, ite_eq_right h', h1]
  · intro w
    have huv1 : (o u v : ZMod 2) + o v u = 1 := by
      have := ho u v
      rw [ite_eq_left huv] at this
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) this
    have two : (2 : ZMod 2) = 0 := rfl
    have hpt : ∀ i, ((if (i = u ∧ w = v) ∨ (i = v ∧ w = u) then o w i else o i w : ℕ) : ZMod 2)
        = o i w + (if i = v then (if w = u then 1 else 0) else 0)
          + (if i = u then (if w = v then 1 else 0) else 0) := by
      intro i
      by_cases h1 : i = u ∧ w = v
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [and_self, true_or, ite_true, ite_eq_right hne, add_zero]
        linear_combination huv1 - (o i w : ZMod 2) * two
      · by_cases h2 : i = v ∧ w = u
        · obtain ⟨rfl, rfl⟩ := h2
          simp only [and_self, or_true, ite_true, ite_eq_right hne.symm, add_zero]
          linear_combination huv1 - (o i w : ZMod 2) * two
        · rw [ite_eq_right (by tauto)]
          have e1 : (if i = v then (if w = u then 1 else 0) else 0 : ZMod 2) = 0 := by
            by_cases a : i = v
            · rw [ite_eq_left a, ite_eq_right fun b => h2 ⟨a, b⟩]
            · rw [ite_eq_right a]
          have e2 : (if i = u then (if w = v then 1 else 0) else 0 : ZMod 2) = 0 := by
            by_cases a : i = u
            · rw [ite_eq_left a, ite_eq_right fun b => h1 ⟨a, b⟩]
            · rw [ite_eq_right a]
          rw [e1, e2, add_zero, add_zero]
    unfold indeg
    rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq' U v, Finset.sum_ite_eq' U u, ite_eq_left hu, ite_eq_left hv,
      Nat.cast_sum]

open Classical in
/-- In a connected component, given two vertices, some other orientation changes the parity of the
in-degree at exactly those two. -/
lemma flip_path {R : ι → ι → Prop} (hs : ∀ i j, R i j → R j i) (hi : ∀ i, ¬ R i i)
    {U : Finset ι} (hU : IsComp R U) {u v : ι} (hu : u ∈ U) (hv : v ∈ U)
    {o : ι → ι → ℕ} (ho : IsOr R o) :
    ∃ o', IsOr R o' ∧ ∀ w, (indeg U o' w : ZMod 2)
      = indeg U o w + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  let C : Finset ι := {x ∈ U | ∃ o', IsOr R o' ∧ ∀ w, (indeg U o' w : ZMod 2)
      = indeg U o w + (if w = u then 1 else 0) + (if w = x then 1 else 0)}
  have hC : C = U := by
    refine hU.2 C (Finset.filter_subset _ _) ⟨u, ?_⟩ ?_
    · refine Finset.mem_filter.2 ⟨hu, o, ho, fun w => ?_⟩
      rw [add_assoc, two, add_zero]
    · intro x hx y hxy
      obtain ⟨hxU, o', ho', h⟩ := Finset.mem_filter.1 hx
      have hyU := hU.1 x hxU y hxy
      obtain ⟨o'', ho'', h''⟩ := flip_edge hs hi hxU hyU hxy ho'
      refine Finset.mem_filter.2 ⟨hyU, o'', ho'', fun w => ?_⟩
      rw [h'', h]
      linear_combination two (if w = x then 1 else 0)
  exact (Finset.mem_filter.1 (hC ▸ hv : v ∈ C)).2

open Classical in
/-- **Step 1** of Lemma 3: a connected component with `e` edges has a vertex cover `S` with
`2·#S ≤ e + 1` (in ordered pairs, `4·#S ≤ 2e + 2`). -/
theorem exists_cover [Fintype ι] {R : ι → ι → Prop} (hs : ∀ i j, R i j → R j i) (hi : ∀ i, ¬ R i i)
    {U : Finset ι} (hU : IsComp R U) :
    ∃ S ⊆ U, (∀ i ∈ U, ∀ j ∈ U, R i j → i ∈ S ∨ j ∈ S) ∧ 4 * #S ≤ deg2 R U + 2 := by
  -- an orientation with the fewest vertices of odd in-degree
  let odd : (ι → ι → ℕ) → Finset ι := fun o => {w ∈ U | Odd (indeg U o w)}
  obtain ⟨o, ho, hmin⟩ : ∃ o, IsOr R o ∧ ∀ o', IsOr R o' → #(odd o) ≤ #(odd o') := by
    have hex : ∃ n, ∃ o, IsOr R o ∧ #(odd o) = n := by
      obtain ⟨o, ho⟩ := exists_isOr hs hi
      exact ⟨_, o, ho, rfl⟩
    obtain ⟨o, ho, h⟩ := Nat.find_spec hex
    exact ⟨o, ho, fun o' ho' => h ▸ Nat.find_min' hex ⟨o', ho', rfl⟩⟩
  have hodd : #(odd o) ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hlt
    have hu' := Finset.mem_filter.1 hu
    have hv' := Finset.mem_filter.1 hv
    obtain ⟨o', ho', h⟩ := flip_path hs hi hU hu'.1 hv'.1 ho
    have hsub : odd o' ⊆ (odd o).erase u := by
      intro w hw
      obtain ⟨hwU, hw⟩ := Finset.mem_filter.1 hw
      rw [← ZMod.natCast_eq_one_iff_odd, h] at hw
      have hne : w ≠ u := by
        rintro rfl
        rw [(ZMod.natCast_eq_one_iff_odd).2 hu'.2] at hw
        simp [huv] at hw
      have hne' : w ≠ v := by
        rintro rfl
        rw [(ZMod.natCast_eq_one_iff_odd).2 hv'.2] at hw
        simp [hne] at hw
      refine Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hwU, ?_⟩⟩
      rw [ite_eq_right hne, ite_eq_right hne', add_zero, add_zero] at hw
      exact ZMod.natCast_eq_one_iff_odd.1 hw
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at h1
    have h2 := hmin o' ho'
    omega
  refine ⟨{w ∈ U | 0 < indeg U o w}, Finset.filter_subset _ _, ?_, ?_⟩
  · intro i hiU j hjU hij
    have h := ho i j
    rw [ite_eq_left hij] at h
    have h1 : o i j ≤ indeg U o j :=
      Finset.single_le_sum (f := fun k => o k j) (fun _ _ => Nat.zero_le _) hiU
    have h2 : o j i ≤ indeg U o i :=
      Finset.single_le_sum (f := fun k => o k i) (fun _ _ => Nat.zero_le _) hjU
    simp only [Finset.mem_filter, hiU, hjU, true_and]
    omega
  · have h1 : 2 * ∑ w ∈ U, indeg U o w = deg2 R U := by
      unfold indeg deg2
      rw [two_mul]
      nth_rewrite 1 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => ho i j
    have h2 : 2 * #{w ∈ U | 0 < indeg U o w} ≤ ∑ w ∈ U, indeg U o w + #(odd o) := by
      have : 2 * #{w ∈ U | 0 < indeg U o w} = ∑ w ∈ U, if 0 < indeg U o w then 2 else 0 := by
        rw [Finset.card_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
      rw [this]
      have : #(odd o) = ∑ w ∈ U, if Odd (indeg U o w) then 1 else 0 := Finset.card_filter _ _
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases h : Odd (indeg U o w)
      · rw [ite_eq_left h]
        split_ifs
        · have := h.pos
          omega
        · omega
      · rw [ite_eq_right h]
        rw [Nat.not_odd_iff_even] at h
        obtain ⟨k, hk⟩ := h
        split_ifs <;> omega
    omega

end Covering

section Kernel

variable {ι : Type*} [Fintype ι]

/-- Kernel vectors of `M` supported on `U`. -/
def kerOn (M : Matrix ι ι ℝ) (U : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {x | (∀ i, ∑ j, M i j * x j = 0) ∧ ∀ i ∉ U, x i = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => ?_, fun i hi => by simp [h2 i hi, h4 i hi]⟩
    simp [mul_add, Finset.sum_add_distrib, h1 i, h3 i]
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => by simp [h2 i hi]⟩
    have : ∀ j, M i j * (c • x) j = c * (M i j * x j) := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, h1 i, mul_zero]

lemma mem_kerOn {M : Matrix ι ι ℝ} {U : Finset ι} {x : ι → ℝ} :
    x ∈ kerOn M U ↔ (∀ i, ∑ j, M i j * x j = 0) ∧ ∀ i ∉ U, x i = 0 := Iff.rfl

/-- The adjacency relation: off-diagonal positions with a nonzero entry. -/
def adjM (M : Matrix ι ι ℝ) (i j : ι) : Prop := i ≠ j ∧ M i j ≠ 0

/-- Arithmetic for the last steps of Lemma 3: nonzero numbers smaller than one whose sum and sum of
squares both equal one are at least three in number. -/
lemma three_le_card {β : Type*} (t : Finset β) (g : β → ℝ) (h0 : ∀ b ∈ t, g b ≠ 0)
    (h1 : ∀ b ∈ t, g b < 1) (hs : ∑ b ∈ t, g b = 1) (hq : ∑ b ∈ t, g b ^ 2 = 1) : 3 ≤ #t := by
  classical
  by_contra h
  have : #t = 0 ∨ #t = 1 ∨ #t = 2 := by omega
  rcases this with h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    simp at hs
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.sum_singleton] at hs
    exact (h1 b (by simp)).ne hs
  · obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hbc] at hs hq
    have : g b * g c = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact h0 b (by simp) h
    · exact h0 c (by simp) h

open Classical in
/-- **Lemma 3** for a connected component `U`: if the kernel is contained in `1^⊥`, then it is zero
or `2k ≤ e − 1` (in ordered pairs, `4k + 2 ≤ 2e`). -/
theorem comp_bound {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1) (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    {U : Finset ι} (hU : IsComp (adjM M) U) :
    kerOn M U = ⊥ ∨ 4 * finrank ℝ (kerOn M U) + 2 ≤ deg2 (adjM M) U := by
  have hsR : ∀ i j, adjM M i j → adjM M j i := fun i j h => ⟨h.1.symm, by rw [← hsymm]; exact h.2⟩
  obtain ⟨S, hSU, hcov, hS⟩ := exists_cover hsR (fun i h => h.1 rfl) hU
  by_contra hcon
  push Not at hcon
  obtain ⟨hbot, hk⟩ := hcon
  -- formula for the row of a vertex outside `S`
  have hrow : ∀ x ∈ kerOn M U, ∀ b ∈ U \ S, x b + ∑ s ∈ S, M b s * x s = 0 := by
    intro x hx b hb
    rw [Finset.mem_sdiff] at hb
    have h1 := hx.1 b
    rw [← Finset.sum_subset (Finset.subset_univ (insert b S)), Finset.sum_insert hb.2, hdiag,
      one_mul] at h1
    · exact h1
    · intro j _ hj
      rw [Finset.mem_insert, not_or] at hj
      by_cases hjU : j ∈ U
      · have : M b j = 0 := by
          by_contra hne
          rcases hcov b hb.1 j hjU ⟨fun e => hj.1 e.symm, hne⟩ with h | h
          · exact hb.2 h
          · exact hj.2 h
        rw [this, zero_mul]
      · rw [hx.2 j hjU, mul_zero]
  -- restriction to `S`
  let ρ : kerOn M U →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x s => (x : ι → ℝ) s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxS : ∀ s ∈ S, (x : ι → ℝ) s = 0 := fun s hs => congrFun hx ⟨s, hs⟩
    ext b
    by_cases hbU : b ∈ U
    · by_cases hbS : b ∈ S
      · exact hxS b hbS
      · have := hrow x x.2 b (Finset.mem_sdiff.2 ⟨hbU, hbS⟩)
        rwa [Finset.sum_eq_zero fun s hs => by rw [hxS s hs, mul_zero], add_zero] at this
    · exact x.2.2 b hbU
  have hle : finrank ℝ (kerOn M U) ≤ #S := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  have heq : finrank ℝ (kerOn M U) = #S := by omega
  have hsurj : Function.Surjective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using heq)).1 hinj
  -- every vertex of `S` has at least three neighbours outside `S`
  have hthree : ∀ s ∈ S, 3 ≤ #{b ∈ U \ S | M s b ≠ 0} := by
    intro s hs
    obtain ⟨x, hx⟩ := hsurj (Pi.single ⟨s, hs⟩ 1)
    have hxs : (x : ι → ℝ) s = 1 := by
      have := congrFun hx ⟨s, hs⟩
      simpa [ρ] using this
    have hxs' : ∀ s' ∈ S, s' ≠ s → (x : ι → ℝ) s' = 0 := by
      intro s' hs' hne
      have := congrFun hx ⟨s', hs'⟩
      rw [Pi.single_eq_of_ne (fun e => hne (congrArg Subtype.val e))] at this
      exact this
    have hxb : ∀ b ∈ U \ S, (x : ι → ℝ) b = - M s b := by
      intro b hb
      have := hrow x x.2 b hb
      rw [Finset.sum_eq_single_of_mem s hs fun s' hs' hne => by rw [hxs' s' hs' hne, mul_zero],
        hxs, mul_one, hsymm b s] at this
      linarith
    -- sums over the whole type reduced to `{s} ∪ (U \ S)`
    have hred : ∀ g : ι → ℝ, ∑ j, g j * (x : ι → ℝ) j = g s - ∑ b ∈ U \ S, g b * M s b := by
      intro g
      have hsn : s ∉ U \ S := fun h => (Finset.mem_sdiff.1 h).2 hs
      rw [← Finset.sum_subset (Finset.subset_univ (insert s (U \ S))), Finset.sum_insert hsn, hxs,
        mul_one, Finset.sum_congr rfl fun b hb => by rw [hxb b hb, mul_neg],
        Finset.sum_neg_distrib, sub_eq_add_neg]
      intro j _ hj
      rw [Finset.mem_insert, not_or, Finset.mem_sdiff, not_and, not_not] at hj
      by_cases hjU : j ∈ U
      · rw [hxs' j (hj.2 hjU) hj.1, mul_zero]
      · rw [x.2.2 j hjU, mul_zero]
    have e1 : ∑ b ∈ U \ S, M s b = 1 := by
      have h1 := hred fun _ => 1
      have h2 := hker x x.2.1
      simp only [one_mul] at h1
      linarith
    have e2 : ∑ b ∈ U \ S, M s b ^ 2 = 1 := by
      have h1 := hred fun j => M s j
      have h2 := x.2.1 s
      rw [hdiag] at h1
      simp only [← pow_two] at h1
      linarith
    refine three_le_card _ (fun b => M s b) (fun b hb => (Finset.mem_filter.1 hb).2)
      (fun b hb => ?_) ?_ ?_
    · have hb := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hb).1).2
      exact hlt s b fun e => hb (e ▸ hs)
    · rw [← e1]
      exact Finset.sum_filter_of_ne fun b _ h => h
    · rw [← e2]
      exact Finset.sum_filter_of_ne fun b _ h h0 => h (by simp [h0])
  -- final count: `2e ≥ 2 · 3 · #S`
  have hcount : 6 * #S ≤ deg2 (adjM M) U := by
    have hA : ∀ s ∈ S, 3 ≤ ∑ b ∈ U \ S, if adjM M s b then 1 else 0 := by
      intro s hs
      refine (hthree s hs).trans ?_
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun b hb => ?_
      have hne : s ≠ b := fun e => (Finset.mem_sdiff.1 hb).2 (e ▸ hs)
      by_cases h : M s b ≠ 0
      · rw [ite_eq_left h, ite_eq_left ⟨hne, h⟩]
      · rw [ite_eq_right h]
        exact Nat.zero_le _
    have hB : 3 * #S ≤ ∑ s ∈ S, ∑ b ∈ U \ S, if adjM M s b then 1 else 0 := by
      rw [mul_comm, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hA
    have hC : ∑ b ∈ U \ S, ∑ s ∈ S, (if adjM M b s then 1 else 0)
        = ∑ s ∈ S, ∑ b ∈ U \ S, if adjM M s b then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      exact if_congr ⟨hsR b s, hsR s b⟩ rfl rfl
    have hD : deg2 (adjM M) U ≥ ∑ b ∈ U \ S, ∑ s ∈ S, (if adjM M b s then 1 else 0)
        + ∑ s ∈ S, ∑ b ∈ U \ S, if adjM M s b then 1 else 0 := by
      unfold deg2
      rw [← Finset.sum_sdiff hSU]
      refine Nat.add_le_add ?_ ?_
      · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hSU
      · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hzero : finrank ℝ (kerOn M U) = 0 := by omega
  exact hbot (Submodule.finrank_eq_zero.1 hzero)

open Classical in
/-- Sum over components: the same bound for every closed set `U`. -/
theorem closed_bound {M : Matrix ι ι ℝ} (hsymm : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 1)
    (hlt : ∀ i j, i ≠ j → M i j < 1) (hker : ∀ x : ι → ℝ, (∀ i, ∑ j, M i j * x j = 0) → ∑ i, x i = 0)
    (U : Finset ι) (hU : Closed (adjM M) U) :
    kerOn M U = ⊥ ∨ 4 * finrank ℝ (kerOn M U) + 2 ≤ deg2 (adjM M) U := by
  have hsR : ∀ i j, adjM M i j → adjM M j i := fun i j h => ⟨h.1.symm, by rw [← hsymm]; exact h.2⟩
  induction U using Finset.strongInduction with
  | H U IH =>
  by_cases hc : IsComp (adjM M) U
  · exact comp_bound hsymm hdiag hlt hker hc
  -- if it is not a component, it splits into two smaller closed sets
  obtain ⟨C, hCU, hCne, hC, hCn⟩ : ∃ C ⊆ U, C.Nonempty ∧ Closed (adjM M) C ∧ C ≠ U := by
    by_contra h
    push Not at h
    exact hc ⟨hU, h⟩
  have hC' : Closed (adjM M) (U \ C) := by
    intro i hi j hij
    rw [Finset.mem_sdiff] at hi ⊢
    exact ⟨hU i hi.1 j hij, fun hj => hi.2 (hC j hj i (hsR i j hij))⟩
  have hs1 : C ⊂ U := lt_of_le_of_ne hCU hCn
  have hs2 : U \ C ⊂ U := Finset.sdiff_ssubset hCU hCne
  have cut : ∀ W ⊆ U, Closed (adjM M) W → Closed (adjM M) (U \ W) → ∀ x ∈ kerOn M U,
      (fun i => if i ∈ W then x i else 0) ∈ kerOn M W := by
    intro W hWU hW hW' x hx
    refine ⟨fun i => ?_, fun i hi => ite_eq_right hi⟩
    by_cases hi : i ∈ W
    · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hx.1 i)
      change M i j * (if j ∈ W then x j else 0) = M i j * x j
      by_cases hj : j ∈ W
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, mul_zero]
        have : M i j = 0 := by
          by_contra hne
          exact hj (hW i hi j ⟨fun e => hj (e ▸ hi), hne⟩)
        rw [this, zero_mul]
    · refine Finset.sum_eq_zero fun j _ => ?_
      change M i j * (if j ∈ W then x j else 0) = 0
      by_cases hj : j ∈ W
      · have : M i j = 0 := by
          by_contra hne
          exact hi (hW j hj i (hsR i j ⟨fun e => hi (e ▸ hj), hne⟩))
        rw [this, zero_mul]
      · rw [ite_eq_right hj, mul_zero]
  have hsup : kerOn M U ≤ kerOn M C ⊔ kerOn M (U \ C) := by
    intro x hx
    have hCC : U \ (U \ C) = C := Finset.sdiff_sdiff_eq_self hCU
    rw [Submodule.mem_sup]
    refine ⟨_, cut C hCU hC hC' x hx, _,
      cut (U \ C) Finset.sdiff_subset hC' (by rwa [hCC]) x hx, ?_⟩
    ext i
    simp only [Pi.add_apply, Finset.mem_sdiff]
    by_cases h1 : i ∈ C
    · simp [h1]
    · by_cases h2 : i ∈ U
      · simp [h1, h2]
      · simp [h1, h2, hx.2 i h2]
  have hdim : finrank ℝ (kerOn M U) ≤ finrank ℝ (kerOn M C) + finrank ℝ (kerOn M (U \ C)) :=
    (Submodule.finrank_mono hsup).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hdeg : deg2 (adjM M) C + deg2 (adjM M) (U \ C) ≤ deg2 (adjM M) U := by
    unfold deg2
    rw [← Finset.sum_sdiff hCU, add_comm]
    refine Nat.add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset Finset.sdiff_subset
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hCU
  rcases IH C hs1 hC with h1 | h1 <;> rcases IH _ hs2 hC' with h2 | h2
  · left
    rw [h1, h2, sup_bot_eq] at hsup
    exact le_bot_iff.1 hsup
  · right
    rw [h1, finrank_bot] at hdim
    omega
  · right
    rw [h2, finrank_bot] at hdim
    omega
  · right
    omega

end Kernel

end Erdos1085
