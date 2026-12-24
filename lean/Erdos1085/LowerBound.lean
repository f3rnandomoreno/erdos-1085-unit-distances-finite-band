/-
Erdős 1085 · equality cases of Lemma 2 and lower bound of Theorem 1.

Construction of the paper: the `2r` vectors `±e_i` and, for `k < j ≤ 2⌊r/2⌋`, the vector `w_k`,
which in the plane of `e_{2i}, e_{2i+1}` is `(3e_{2i} + 4e_{2i+1})/5` if `k = 2i` and
`(−4e_{2i} + 3e_{2i+1})/5` if `k = 2i + 1`. The `w_k` are pairwise orthogonal, and each of them is
nonorthogonal only to the four vectors `±e` of its plane.
-/
import Erdos1085.Defs
import Erdos1085.Orthogonal
import Erdos1085.UpperBound

open scoped Finset
open Module (finrank)

namespace Erdos1085

section Construction

/-- The vector `e_i` of the standard basis of `ℝ^r`, or zero if `i ≥ r`. -/
noncomputable def bas (r i : ℕ) : EuclideanSpace ℝ (Fin r) :=
  if h : i < r then EuclideanSpace.single ⟨i, h⟩ 1 else 0

lemma inner_bas {r i j : ℕ} (hi : i < r) (hj : j < r) :
    inner ℝ (bas r i) (bas r j) = if i = j then 1 else 0 := by
  unfold bas
  rw [dite_eq_left hi, dite_eq_left hj, EuclideanSpace.inner_single_left]
  simp [Fin.ext_iff]

/-- The other coordinate of the plane of `k`. -/
def par (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

/-- The sign that makes the two vectors of each plane orthogonal. -/
def sgn (k : ℕ) : ℝ := if k % 2 = 0 then 1 else -1

lemma sgn_sq (k : ℕ) : sgn k * sgn k = 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- The vectors added to `±e_i`. -/
noncomputable def wv (r k : ℕ) : EuclideanSpace ℝ (Fin r) :=
  (3 / 5 : ℝ) • bas r k + (4 / 5 * sgn k : ℝ) • bas r (par k)

lemma par_lt {r k : ℕ} (hk : k < 2 * (r / 2)) : par k < r := by
  unfold par
  split_ifs <;> omega

lemma par_ne (k : ℕ) : par k ≠ k := by
  unfold par
  split_ifs <;> omega

lemma inner_wv_bas {r k i : ℕ} (hk : k < 2 * (r / 2)) (hi : i < r) :
    inner ℝ (wv r k) (bas r i)
      = 3 / 5 * (if k = i then 1 else 0) + 4 / 5 * sgn k * (if par k = i then 1 else 0) := by
  have hk' : k < r := by omega
  rw [wv, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_bas hk' hi,
    inner_bas (par_lt hk) hi]

lemma inner_wv {r k l : ℕ} (hk : k < 2 * (r / 2)) (hl : l < 2 * (r / 2)) :
    inner ℝ (wv r k) (wv r l) = if k = l then 1 else 0 := by
  have hl' : l < r := by omega
  conv_lhs => rw [wv.eq_def r l]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_wv_bas hk hl',
    inner_wv_bas hk (par_lt hl)]
  by_cases h : k = l
  · subst h
    have h1 := par_ne k
    have h2 := sgn_sq k
    rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h1.symm, ite_eq_left rfl]
    linear_combination (16 / 25 : ℝ) * h2
  · rw [ite_eq_right h]
    by_cases h1 : par k = l
    · have h2 : k = par l := by
        subst h1
        unfold par
        split_ifs <;> omega
      have h3 : sgn l = - sgn k := by
        subst h1
        unfold sgn par
        split_ifs <;> first | omega | norm_num
      have h4 : par k ≠ par l := by
        rw [← h2]
        exact par_ne k
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h4, h3]
      ring
    · have h2 : k ≠ par l := by
        intro h2
        apply h1
        subst h2
        unfold par
        split_ifs <;> omega
      have h4 : par k ≠ par l := by
        unfold par
        split_ifs <;> omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
      ring

open Classical in
/-- The `2r` vectors `±e_i`. -/
noncomputable def cross (r : ℕ) : Finset (EuclideanSpace ℝ (Fin r)) :=
  (Finset.range r).image (bas r) ∪ (Finset.range r).image fun i => - bas r i

lemma mem_cross {r : ℕ} {v : EuclideanSpace ℝ (Fin r)} :
    v ∈ cross r ↔ ∃ i < r, v = bas r i ∨ v = - bas r i := by
  classical
  simp only [cross, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

lemma card_cross (r : ℕ) : #(cross r) = 2 * r := by
  classical
  have hinj : Set.InjOn (bas r) (Finset.range r) := by
    intro i hi j hj h
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    by_contra hne
    have h1 := inner_bas hi hj
    rw [← h, inner_bas hi hi, ite_eq_left rfl, ite_eq_right hne] at h1
    exact one_ne_zero h1
  unfold cross
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn,
    Finset.card_range]
  · ring
  · exact fun i hi j hj h => hinj hi hj (neg_injective h)
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 hv'
    rw [Finset.mem_range] at hi hj
    have h1 := inner_bas hi hi
    nth_rewrite 1 [← h] at h1
    rw [inner_neg_left, inner_bas hj hi, ite_eq_left rfl] at h1
    split_ifs at h1 <;> norm_num at h1

lemma norm_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E}
    (h : inner ℝ v v = (1 : ℝ)) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma norm_cross {r : ℕ} {v : EuclideanSpace ℝ (Fin r)} (hv : v ∈ cross r) : ‖v‖ = 1 := by
  obtain ⟨i, hi, h⟩ := mem_cross.1 hv
  have h1 : ‖bas r i‖ = 1 := norm_of_inner (by rw [inner_bas hi hi, ite_eq_left rfl])
  rcases h with rfl | rfl
  · exact h1
  · rw [norm_neg, h1]

lemma dn_cross (r : ℕ) : dn (cross r) ≤ 2 * r := by
  classical
  rw [← card_cross r]
  unfold dn
  refine (Finset.sum_le_card_nsmul _ _ 1 fun v hv => ?_).trans (by simp)
  rw [← Finset.card_singleton (-v)]
  refine Finset.card_le_card fun w hw => ?_
  obtain ⟨hwV, hne, hin⟩ := mem_nbr.1 hw
  obtain ⟨i, hi, hvi⟩ := mem_cross.1 hv
  obtain ⟨j, hj, hwj⟩ := mem_cross.1 hwV
  clear hw hwV hv
  have hij : i = j := by
    by_contra h
    apply hin
    have := inner_bas hi hj
    rw [ite_eq_right h] at this
    rcases hvi with rfl | rfl <;> rcases hwj with rfl | rfl <;> simp [this]
  subst hij
  rw [Finset.mem_singleton]
  rcases hvi with rfl | rfl <;> rcases hwj with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · rw [neg_neg]
  · exact absurd rfl hne

open Classical in
/-- The extremal set with `2r + j` vectors. -/
noncomputable def ext (r j : ℕ) : Finset (EuclideanSpace ℝ (Fin r)) :=
  cross r ∪ (Finset.range j).image (wv r)

/-- Adding a vector with at most `m` neighbours adds at most `m` edges. -/
lemma dn_insert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {V t : Finset E} {x : E} (hx : x ∉ V) (ht : ∀ w ∈ V, inner ℝ x w ≠ 0 → w ∈ t) :
    dn (insert x V) ≤ dn V + 2 * #t := by
  obtain rfl : ‹DecidableEq E› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  have h := dn_delete (V := insert x V) (T := {x}) (by simp)
  have h1 : insert x V \ {x} = V := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hx]
  have h2 : #(nbr (insert x V) x) ≤ #t := by
    refine Finset.card_le_card fun w hw => ?_
    obtain ⟨a, b, c⟩ := mem_nbr.1 hw
    exact ht w ((Finset.mem_insert.1 a).resolve_left b) c
  have h3 := Finset.card_le_card (Finset.sdiff_subset (s := nbr (insert x V) x) (t := {x}))
  rw [h1, Finset.sum_singleton, Finset.sum_singleton] at h
  omega

lemma ext_spec {r : ℕ} (j : ℕ) (hj : j ≤ 2 * (r / 2)) :
    (∀ v ∈ ext r j, ‖v‖ = 1) ∧ #(ext r j) = 2 * r + j ∧ dn (ext r j) ≤ 2 * r + 8 * j := by
  classical
  induction j with
  | zero =>
    have : ext r 0 = cross r := by simp [ext]
    rw [this]
    exact ⟨fun v hv => norm_cross hv, card_cross r, dn_cross r⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hj' : j < 2 * (r / 2) := by omega
    have hjr : j < r := by omega
    have hins : ext r (j + 1) = insert (wv r j) (ext r j) := by
      unfold ext
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    have hww : inner ℝ (wv r j) (wv r j) = (1 : ℝ) := by rw [inner_wv hj' hj', ite_eq_left rfl]
    have hnb : ∀ w ∈ ext r j, inner ℝ (wv r j) w ≠ 0 →
        w = bas r j ∨ w = - bas r j ∨ w = bas r (par j) ∨ w = - bas r (par j) := by
      intro w hw hne
      rw [ext, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with hw | ⟨k, hk, rfl⟩
      · obtain ⟨i, hi, h⟩ := mem_cross.1 hw
        have hin := inner_wv_bas hj' hi
        by_cases e1 : j = i
        · subst e1
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · by_cases e2 : par j = i
          · subst e2
            rcases h with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          · rw [ite_eq_right e1, ite_eq_right e2] at hin
            exfalso
            apply hne
            rcases h with rfl | rfl <;> simp [hin]
      · rw [Finset.mem_range] at hk
        rw [inner_wv hj' (by omega), ite_eq_right (by omega)] at hne
        exact absurd rfl hne
    have hnot : wv r j ∉ ext r j := by
      intro hmem
      have h35 : inner ℝ (wv r j) (bas r j) = (3 / 5 : ℝ) := by
        rw [inner_wv_bas hj' hjr, ite_eq_left rfl, ite_eq_right (par_ne j)]
        ring
      have b1 := inner_bas hjr hjr
      have b2 := inner_bas (par_lt hj') hjr
      rw [ite_eq_left rfl] at b1
      rw [ite_eq_right (par_ne j)] at b2
      rcases hnb _ hmem (by rw [hww]; exact one_ne_zero) with h | h | h | h <;>
        rw [h] at h35 <;> simp only [inner_neg_left, b1, b2] at h35 <;> norm_num at h35
    rw [hins]
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact norm_of_inner hww
      · exact h1 v hv
    · rw [Finset.card_insert_of_notMem hnot, h2]
      ring
    · have h4 := dn_insert (t := {bas r j, - bas r j, bas r (par j), - bas r (par j)}) hnot
        fun w hw hne => by simpa using hnb w hw hne
      have h5 : #({bas r j, - bas r j, bas r (par j), - bas r (par j)} : Finset _) ≤ 4 :=
        Finset.card_le_four
      omega

/-- **Lemma 2, equality**: for `2r ≤ n ≤ 2r + 2⌊r/2⌋` there are `n` distinct unit vectors of `ℝ^r`
with exactly `4n − 7r` nonorthogonal pairs. -/
theorem orth_eq (r n : ℕ) (h1 : 2 * r ≤ n) (h2 : n ≤ 2 * r + 2 * (r / 2)) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin r)),
      (∀ v ∈ V, ‖v‖ = 1) ∧ #V = n ∧ nonOrthNum V + 7 * r = 4 * n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨a, b, c⟩ := ext_spec (r := r) j (by omega)
  refine ⟨ext r j, a, b, ?_⟩
  have h := orth_ge (ext r j) a
  rw [dn_eq] at c
  rw [b, finrank_euclideanSpace_fin] at h
  omega

end Construction

/-- Dividing unit vectors by `√2` turns "orthogonal" into "at distance one". -/
lemma points_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Finset E)
    (hV : ∀ v ∈ V, ‖v‖ = 1) :
    ∃ P : Finset E, #P = #V ∧ nonUnit2 P = 2 * nonOrthNum V := by
  classical
  have h2 : (1 / √2 : ℝ) ≠ 0 := by positivity
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  have hg : Function.Injective fun v : E => (1 / √2 : ℝ) • v := smul_right_injective E h2
  refine ⟨V.image fun v => (1 / √2 : ℝ) • v, Finset.card_image_of_injective _ hg, ?_⟩
  rw [two_mul_nonOrthNum]
  refine dnum_image hg.injOn fun v hv w hw _ => ?_
  have h : dist ((1 / √2 : ℝ) • v) ((1 / √2 : ℝ) • w) ^ 2 = 1 - inner ℝ v w := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq,
      norm_sub_sq_real, hV v hv, hV w hw]
    ring
  rw [Ne, not_iff_not, ← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, h]
  constructor
  · intro h
    rw [h, sub_zero]
  · intro h
    linarith

/-- **Lower bound** of Theorem 1, in a wider range: `2d ≤ n ≤ 2d + 2⌊d/2⌋`. -/
theorem exists_points (d n : ℕ) (h1 : 2 * d ≤ n) (h2 : n ≤ 2 * d + 2 * (d / 2)) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)), #P = n ∧
      unitDistNum P + 4 * n = n.choose 2 + 7 * d := by
  obtain ⟨V, hV, hn, he⟩ := orth_eq d n h1 h2
  obtain ⟨P, hP, hPV⟩ := points_of_unit V hV
  refine ⟨P, hP.trans hn, ?_⟩
  have h := unitDistNum_add P
  rw [hP, hn, hPV] at h
  omega

end Erdos1085
