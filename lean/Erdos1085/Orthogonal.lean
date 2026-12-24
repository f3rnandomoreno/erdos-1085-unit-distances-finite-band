/-
Erdős 1085 · Lemma 2 of the paper (`orth`), the inequality.

Among `n` distinct unit vectors spanning a space of dimension `r` there are at least `4n − 7r`
nonorthogonal pairs. The induction is on the set of vectors, with `r` the dimension of its span,
and everything is counted in ordered pairs (that is, doubled).
-/
import Erdos1085.Defs

open scoped Finset
open Module (finrank)

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- Neighbours of `v` in `V`: the elements of `V` other than `v` that are not orthogonal to it. -/
noncomputable def nbr (V : Finset E) (v : E) : Finset E := {w ∈ V | w ≠ v ∧ inner ℝ v w ≠ 0}

lemma mem_nbr {V : Finset E} {v w : E} : w ∈ nbr V v ↔ w ∈ V ∧ w ≠ v ∧ inner ℝ v w ≠ 0 := by
  classical
  simp [nbr]

lemma nbr_symm {V : Finset E} {v w : E} (hv : v ∈ V) (h : w ∈ nbr V v) : v ∈ nbr V w := by
  rw [mem_nbr] at h ⊢
  exact ⟨hv, h.2.1.symm, by rw [real_inner_comm]; exact h.2.2⟩

/-- Degree sum: twice the number of nonorthogonal pairs. -/
noncomputable def dn (V : Finset E) : ℕ := ∑ v ∈ V, #(nbr V v)

lemma dn_eq (V : Finset E) : dn V = 2 * nonOrthNum V := by
  rw [two_mul_nonOrthNum]
  unfold dn dnum
  refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
  ext w
  simp only [mem_nbr, Finset.mem_filter]

open Classical in
/-- Deleting `T` loses the edges that meet `T`. -/
lemma dn_delete {V T : Finset E} (hT : T ⊆ V) :
    dn V = dn (V \ T) + ∑ w ∈ T, #(nbr V w) + ∑ w ∈ T, #(nbr V w \ T) := by
  have h1 : dn V = ∑ v ∈ V \ T, #(nbr V v) + ∑ w ∈ T, #(nbr V w) :=
    (Finset.sum_sdiff hT).symm
  have h2 : ∀ v ∈ V \ T, #(nbr V v) = #(nbr (V \ T) v) + #({w ∈ T | inner ℝ v w ≠ 0}) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [mem_nbr, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨a, b, c⟩
        by_cases hw : w ∈ T
        · exact Or.inr ⟨hw, c⟩
        · exact Or.inl ⟨⟨a, hw⟩, b, c⟩
      · rintro (⟨⟨a, _⟩, b, c⟩ | ⟨a, c⟩)
        · exact ⟨a, b, c⟩
        · exact ⟨hT a, fun e => hv.2 (e ▸ a), c⟩
    · rw [Finset.disjoint_left]
      intro w hw hw'
      exact (Finset.mem_sdiff.1 (mem_nbr.1 hw).1).2 (Finset.mem_filter.1 hw').1
  have h3 : ∑ v ∈ V \ T, #({w ∈ T | inner ℝ v w ≠ 0}) = ∑ w ∈ T, #(nbr V w \ T) := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := V \ T) (t := T) (fun v w : E => inner ℝ v w ≠ 0)
    unfold Finset.bipartiteAbove Finset.bipartiteBelow at this
    rw [this]
    refine Finset.sum_congr rfl fun w hw => ?_
    congr 1
    ext v
    simp only [mem_nbr, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨⟨a, fun e => b (e ▸ hw), by rwa [real_inner_comm]⟩, b⟩
    · rintro ⟨⟨a, _, c⟩, b⟩
      exact ⟨⟨a, b⟩, by rwa [real_inner_comm]⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, h3]
  unfold dn
  ring

/-- The dimension drops by `finrank (span X)` if the remaining vectors are orthogonal to `X`. -/
lemma finrank_drop [FiniteDimensional ℝ E] {V W X : Finset E} (hW : W ⊆ V) (hX : X ⊆ V)
    (h : ∀ y ∈ W, ∀ x ∈ X, inner ℝ x y = 0) :
    finrank ℝ (Submodule.span ℝ (W : Set E)) + finrank ℝ (Submodule.span ℝ (X : Set E))
      ≤ finrank ℝ (Submodule.span ℝ (V : Set E)) := by
  set K := Submodule.span ℝ (X : Set E)
  have hKV : K ≤ Submodule.span ℝ (V : Set E) := Submodule.span_mono (by exact_mod_cast hX)
  have hle : Submodule.span ℝ (W : Set E) ≤ Kᗮ ⊓ Submodule.span ℝ (V : Set E) := by
    refine le_inf ?_ (Submodule.span_mono (by exact_mod_cast hW))
    rw [Submodule.span_le]
    intro y hy
    have : K ≤ (Submodule.span ℝ {y})ᗮ := by
      rw [Submodule.span_le]
      intro x hx
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h y hy x hx)
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro k hk
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (this hk)
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal hKV
  have h2 := Submodule.finrank_mono hle
  omega

open Classical in
/-- **Reduction** (the paragraph "Reduction" of the paper, in ordered pairs and using parity). -/
lemma reduce [FiniteDimensional ℝ E] {V T X : Finset E} (hT : T ⊆ V) (hX : X ⊆ V)
    (hort : ∀ y ∈ V \ T, ∀ x ∈ X, inner ℝ x y = 0)
    (IH : 8 * #(V \ T) ≤ dn (V \ T) + 14 * finrank ℝ (Submodule.span ℝ ((V \ T : Finset E) : Set E)))
    (h : 8 * #T ≤ ∑ w ∈ T, #(nbr V w) + ∑ w ∈ T, #(nbr V w \ T) + 1
      + 14 * finrank ℝ (Submodule.span ℝ (X : Set E))) :
    8 * #V ≤ dn V + 14 * finrank ℝ (Submodule.span ℝ (V : Set E)) := by
  have h1 := dn_delete hT
  have h2 := finrank_drop Finset.sdiff_subset hX hort
  have h3 := Finset.card_sdiff_add_card_eq_card hT
  have h4 := dn_eq V
  have h5 := dn_eq (V \ T)
  omega

lemma finrank_pair {v a : E} (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) (h1 : a ≠ v) (h2 : a ≠ -v) :
    finrank ℝ (Submodule.span ℝ ({v, a} : Set E)) = 2 := by
  have hli : LinearIndependent ℝ ![v, a] := by
    rw [linearIndependent_fin2]
    refine ⟨fun h => ?_, fun c h => ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      simp [h] at ha
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero] at h
      have hc : |c| = 1 := by
        have := congrArg norm h
        rwa [norm_smul, ha, hv, mul_one, Real.norm_eq_abs] at this
      rcases eq_or_eq_neg_of_abs_eq hc with rfl | rfl
      · exact h1 (by simpa using h)
      · exact h2 (by rw [← h]; simp)
  have := finrank_span_eq_card hli
  have hr : Set.range ![v, a] = {v, a} := by
    ext x
    simp [eq_comm, or_comm]
  rwa [hr, Fintype.card_fin] at this

lemma finrank_orthonormal {X : Finset E} (h1 : ∀ x ∈ X, ‖x‖ = 1)
    (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → inner ℝ x y = 0) :
    finrank ℝ (Submodule.span ℝ (X : Set E)) = #X := by
  have : Orthonormal ℝ (fun x : X => (x : E)) :=
    ⟨fun x => h1 x x.2, fun x y hxy => h2 x x.2 y y.2 fun e => hxy (Subtype.ext e)⟩
  exact finrank_span_finset_eq_card this.linearIndependent

open Classical in
/-- **Lemma 2, inequality**, in the form used by the induction: for distinct unit vectors,
`8·#V ≤ 2e + 14·dim span V`. -/
theorem orth_bound [FiniteDimensional ℝ E] (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    8 * #V ≤ dn V + 14 * finrank ℝ (Submodule.span ℝ (V : Set E)) := by
  induction V using Finset.strongInduction with
  | H V IH =>
  by_contra hcon
  -- what a minimal counterexample must satisfy
  have key : ∀ T ⊆ V, T.Nonempty → ∀ X ⊆ V, (∀ y ∈ V \ T, ∀ x ∈ X, inner ℝ x y = 0) →
      ∑ w ∈ T, #(nbr V w) + ∑ w ∈ T, #(nbr V w \ T) + 1
        + 14 * finrank ℝ (Submodule.span ℝ (X : Set E)) < 8 * #T := by
    intro T hT hne X hX hort
    by_contra h
    push Not at h
    refine hcon (reduce hT hX hort (IH _ ?_ ?_) h)
    · exact Finset.sdiff_ssubset hT hne
    · exact fun v hv => hV v (Finset.sdiff_subset hv)
  have hnV : ∀ v, nbr V v ⊆ V := fun v w hw => (mem_nbr.1 hw).1
  have horth : ∀ {v y : E}, y ∈ V → y ≠ v → y ∉ nbr V v → inner ℝ v y = 0 := by
    intro v y hy hne hn
    by_contra h
    exact hn (mem_nbr.2 ⟨hy, hne, h⟩)
  -- (a) every degree is 2 or 3
  have hdeg : ∀ v ∈ V, #(nbr V v) = 2 ∨ #(nbr V v) = 3 := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro h
      have := hV v hv
      simp [h] at this
    have hvn : v ∉ nbr V v := fun h => (mem_nbr.1 h).2.1 rfl
    have h4 : #(nbr V v) < 4 := by
      have := key {v} (by simpa using hv) (by simp) ∅ (by simp) (by simp)
      rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hvn, Finset.card_singleton] at this
      omega
    have h1 := key (insert v (nbr V v)) (Finset.insert_subset hv (hnV v)) (by simp) {v}
      (by simpa using hv) (by
        intro y hy x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
        exact horth hy.1 hy.2.1 hy.2.2)
    rw [Finset.coe_singleton, finrank_span_singleton hv0, Finset.card_insert_of_notMem hvn,
      Finset.sum_insert hvn] at h1
    omega
  -- (b) two non-opposite neighbours have degree 3 and no common neighbour
  have hpair : ∀ v ∈ V, ∀ a ∈ nbr V v, a ≠ -v →
      #(nbr V v) = 3 ∧ #(nbr V a) = 3 ∧ Disjoint (nbr V v) (nbr V a) ∧
        #(nbr V v ∪ nbr V a) = 6 := by
    intro v hv a hav hne
    have haV := hnV v hav
    have hva := nbr_symm hv hav
    have hT : nbr V v ∪ nbr V a ⊆ V := Finset.union_subset (hnV v) (hnV a)
    have hvT : v ∈ nbr V v ∪ nbr V a := Finset.mem_union_right _ hva
    have haT : a ∈ nbr V v ∪ nbr V a := Finset.mem_union_left _ hav
    have h1 := key (nbr V v ∪ nbr V a) hT ⟨v, hvT⟩ {v, a}
      (by simp [Finset.insert_subset_iff, hv, haV]) (by
        intro y hy x hx
        simp only [Finset.mem_sdiff] at hy
        have hyv : y ≠ v := fun e => hy.2 (e ▸ hvT)
        have hya : y ≠ a := fun e => hy.2 (e ▸ haT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact horth hy.1 hyv fun h => hy.2 (Finset.mem_union_left _ h)
        · exact horth hy.1 hya fun h => hy.2 (Finset.mem_union_right _ h))
    rw [Finset.coe_pair, finrank_pair (hV v hv) (hV a haV) (mem_nbr.1 hav).2.1 hne] at h1
    have h2 := Finset.card_union_add_card_inter (nbr V v) (nbr V a)
    have hdv := hdeg v hv
    have hda := hdeg a haV
    -- bound on the degree sum of a `T` that isolates a vertex
    have hsum : ∀ u ∈ nbr V v ∪ nbr V a,
        #(nbr V u) + 2 * (#(nbr V v ∪ nbr V a) - 1) ≤ ∑ w ∈ nbr V v ∪ nbr V a, #(nbr V w) := by
      intro u hu
      rw [← Finset.add_sum_erase _ _ hu, ← Finset.card_erase_of_mem hu]
      refine Nat.add_le_add_left ?_ _
      rw [mul_comm, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun w hw => ?_
      have := hdeg w (hT (Finset.mem_of_mem_erase hw))
      omega
    have h3 := hsum v hvT
    have h4 := hsum a haT
    have h5 : #(nbr V v ∩ nbr V a) = 0 ∧ #(nbr V v ∪ nbr V a) = 6 := by omega
    refine ⟨by omega, by omega, ?_, h5.2⟩
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    exact h5.1
  -- (c) every degree is 3
  have hex : ∀ v ∈ V, ∃ a ∈ nbr V v, a ≠ -v := by
    intro v hv
    refine Finset.exists_mem_ne ?_ _
    have := hdeg v hv
    omega
  have hdeg3 : ∀ v ∈ V, #(nbr V v) = 3 := by
    intro v hv
    obtain ⟨a, ha, hne⟩ := hex v hv
    exact (hpair v hv a ha hne).1
  have hVne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hcon
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨a, hav, hne⟩ := hex v hv
  obtain ⟨-, ha3, hdis, h6⟩ := hpair v hv a hav hne
  have haV := hnV v hav
  have hva := nbr_symm hv hav
  have hT : nbr V v ∪ nbr V a ⊆ V := Finset.union_subset (hnV v) (hnV a)
  set T := nbr V v ∪ nbr V a with hTdef
  have hvT : v ∈ T := Finset.mem_union_right _ hva
  have haT : a ∈ T := Finset.mem_union_left _ hav
  have hS : ∑ w ∈ T, #(nbr V w) = 18 := by
    rw [Finset.sum_congr rfl fun w hw => hdeg3 w (hT hw), Finset.sum_const, h6]
    rfl
  -- no edge leaves `T`
  have hout : ∀ w ∈ T, nbr V w ⊆ T := by
    have h1 := key T hT ⟨v, hvT⟩ {v, a}
      (by simp [Finset.insert_subset_iff, hv, haV]) (by
        intro y hy x hx
        simp only [Finset.mem_sdiff] at hy
        have hyv : y ≠ v := fun e => hy.2 (e ▸ hvT)
        have hya : y ≠ a := fun e => hy.2 (e ▸ haT)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact horth hy.1 hyv fun h => hy.2 (Finset.mem_union_left _ h)
        · exact horth hy.1 hya fun h => hy.2 (Finset.mem_union_right _ h))
    rw [Finset.coe_pair, finrank_pair (hV v hv) (hV a haV) (mem_nbr.1 hav).2.1 hne, hS, h6] at h1
    have h0 : ∑ w ∈ T, #(nbr V w \ T) = 0 := by omega
    intro w hw
    have := (Finset.sum_eq_zero_iff.1 h0) w hw
    rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at this
  -- three pairwise orthogonal vectors inside `T`
  have hnega : -a ∉ nbr V a := by
    intro h
    refine Finset.disjoint_left.1 hdis (mem_nbr.2 ⟨hnV a h, ?_, ?_⟩) h
    · intro e
      exact hne (by rw [← e, neg_neg])
    · rw [inner_neg_right, neg_ne_zero]
      exact (mem_nbr.1 hav).2.2
  have h2 : #((nbr V a).erase v) = 2 := by
    rw [Finset.card_erase_of_mem hva, ha3]
  obtain ⟨c, c', hcc, hE⟩ := Finset.card_eq_two.1 h2
  have hc : c ∈ (nbr V a).erase v := by simp [hE]
  have hc' : c' ∈ (nbr V a).erase v := by simp [hE]
  rw [Finset.mem_erase] at hc hc'
  have hdc := (hpair a haV c hc.2 fun e => hnega (e ▸ hc.2)).2.2.1
  have hdc' := (hpair a haV c' hc'.2 fun e => hnega (e ▸ hc'.2)).2.2.1
  have o1 : inner ℝ c v = 0 := horth hv hc.1.symm (Finset.disjoint_left.1 hdc hva)
  have o2 : inner ℝ c' v = 0 := horth hv hc'.1.symm (Finset.disjoint_left.1 hdc' hva)
  have o3 : inner ℝ c c' = 0 := horth (hnV a hc'.2) hcc.symm (Finset.disjoint_left.1 hdc hc'.2)
  have hcV := hnV a hc.2
  have hcV' := hnV a hc'.2
  have hX : ({v, c, c'} : Finset E) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hvT
    · exact Finset.mem_union_right _ hc.2
    · exact Finset.mem_union_right _ hc'.2
  have h1 := key T hT ⟨v, hvT⟩ {v, c, c'} (hX.trans hT) (by
    intro y hy x hx
    rw [Finset.mem_sdiff] at hy
    exact horth hy.1 (fun e => hy.2 (e ▸ hX hx)) fun h => hy.2 (hout x (hX hx) h))
  rw [finrank_orthonormal (fun x hx => hV x (hT (hX hx))) (by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hxy
        | assumption
        | rwa [real_inner_comm]),
    Finset.card_eq_three.2 ⟨v, c, c', hc.1.symm, hc'.1.symm, hcc, rfl⟩, h6] at h1
  omega

/-- **Lemma 2, inequality** (`orth`): among the vectors of a finite set `V` of unit vectors of a
Euclidean space of dimension `r` there are at least `4·#V − 7r` nonorthogonal pairs. -/
theorem orth_ge [FiniteDimensional ℝ E] (V : Finset E) (hV : ∀ v ∈ V, ‖v‖ = 1) :
    4 * #V ≤ nonOrthNum V + 7 * finrank ℝ E := by
  have h1 := orth_bound V hV
  have h2 := Submodule.finrank_le (Submodule.span ℝ (V : Set E))
  rw [dn_eq] at h1
  omega

end Erdos1085
