/-
Erdős 1085 · upper bound (§3 and §4 of the paper) and extremal sets on a sphere.

For a finite set `P` we use the matrix `M p q = 1 − |p − q|²`.

* Case 1: if some `y` in the kernel has `∑ y ≠ 0`, the points lie on a sphere of radius `1/√2`
  (seen directly, with centre `∑ y_p p / ∑ y_p`), and Lemma 2 gives the bound.
* Case 2: if the kernel lies in `1^⊥`, it contains every `x` with `∑ x_p = 0`, `∑ x_p p = 0` and
  `∑ x_p |p|² = 0`, so its dimension is at least `n − d − 2`, and Lemma 3 gives the bound.
-/
import Erdos1085.Defs
import Erdos1085.Orthogonal
import Erdos1085.Components

open scoped Finset
open Module (finrank)

namespace Erdos1085

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Twice the number of pairs of points at distance other than one. -/
noncomputable def nonUnit2 (P : Finset E) : ℕ := dnum (fun v w : E => ¬ dist v w = 1) P

omit [InnerProductSpace ℝ E] in
lemma unitDistNum_add (P : Finset E) :
    2 * unitDistNum P + nonUnit2 P = 2 * (#P).choose 2 := by
  rw [two_mul_unitDistNum]
  exact dnum_add_dnum_not _ P

/-- The matrix `M` of §3: `M p q = 1 − |p − q|²` (on the diagonal, `1`). -/
noncomputable def distM (P : Finset E) : Matrix P P ℝ := fun p q => 1 - ‖(p : E) - q‖ ^ 2

omit [InnerProductSpace ℝ E] in
lemma distM_ne_zero {P : Finset E} (p q : P) : distM P p q ≠ 0 ↔ ¬ dist (p : E) q = 1 := by
  rw [not_iff_not, dist_eq_norm, distM, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

omit [InnerProductSpace ℝ E] in
lemma deg2_distM (P : Finset E) : deg2 (adjM (distM P)) Finset.univ = nonUnit2 P := by
  classical
  unfold deg2 nonUnit2 dnum
  rw [← Finset.sum_coe_sort P]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_filter, ← Finset.sum_coe_sort P]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hiff : adjM (distM P) p q ↔ ((q : E) ≠ p ∧ ¬ dist (p : E) q = 1) := by
    unfold adjM
    rw [distM_ne_zero]
    refine and_congr_left' ?_
    rw [ne_comm, Ne, Ne, Subtype.ext_iff]
  by_cases h : adjM (distM P) p q
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h')]

/-- **Case 1**: a kernel vector with nonzero sum puts the points on a sphere of radius `1/√2`. -/
lemma sphere_of_ker {P : Finset E} {y : P → ℝ} (hy : ∀ p, ∑ q, distM P p q * y q = 0)
    (hs : ∑ q, y q ≠ 0) : ∃ c : E, ∀ p ∈ P, ‖p - c‖ ^ 2 = 1 / 2 := by
  -- normalisation
  obtain ⟨z, hz, hz1⟩ : ∃ z : P → ℝ, (∀ p, ∑ q, distM P p q * z q = 0) ∧ ∑ q, z q = 1 := by
    refine ⟨fun q => y q / ∑ q, y q, fun p => ?_, ?_⟩
    · have : ∀ q, distM P p q * (y q / ∑ q, y q) = distM P p q * y q / ∑ q, y q :=
        fun q => by ring
      rw [Finset.sum_congr rfl fun q _ => this q, ← Finset.sum_div, hy, zero_div]
    · rw [← Finset.sum_div, div_self hs]
  let c : E := ∑ q, z q • (q : E)
  let κ : ℝ := ∑ q, z q * ‖(q : E) - c‖ ^ 2
  have hc0 : ∑ q, z q • ((q : E) - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hz1, one_smul]
    exact sub_self c
  have h1 : ∀ p : P, ‖(p : E) - c‖ ^ 2 + κ = 1 := by
    intro p
    have e : ∀ q : P, distM P p q * z q = z q - z q * ‖(p : E) - c‖ ^ 2
        + 2 * inner ℝ ((p : E) - c) (z q • ((q : E) - c)) - z q * ‖(q : E) - c‖ ^ 2 := by
      intro q
      have : (p : E) - q = ((p : E) - c) - ((q : E) - c) := by abel
      rw [distM, this, norm_sub_sq_real, real_inner_smul_right]
      ring
    have h := hz p
    rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum, hc0,
      inner_zero_right, hz1] at h
    linarith
  have h2 : κ = 1 / 2 := by
    have : κ = ∑ q, z q * (1 - κ) :=
      Finset.sum_congr rfl fun q _ => by rw [← h1 q]; ring
    rw [← Finset.sum_mul, hz1] at this
    linarith
  exact ⟨c, fun p hp => by linarith [h1 ⟨p, hp⟩]⟩

/-- Points on a sphere of radius `1/√2` satisfy the bound of Lemma 2. Valid for every `n`. -/
lemma sphere_bound [FiniteDimensional ℝ E] {P : Finset E} {c : E}
    (h : ∀ p ∈ P, ‖p - c‖ ^ 2 = 1 / 2) : 8 * #P ≤ nonUnit2 P + 14 * finrank ℝ E := by
  classical
  let g : E → E := fun p => √2 • (p - c)
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hg : Function.Injective g := fun p q hpq => by
    simpa using smul_right_injective E h2 hpq
  have hin : ∀ p ∈ P, ∀ q ∈ P, inner ℝ (g p) (g q) = 1 - ‖p - q‖ ^ 2 := by
    intro p hp q hq
    have : p - q = (p - c) - (q - c) := by abel
    rw [this, norm_sub_sq_real, h p hp, h q hq, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, hsq]
    ring
  have hunit : ∀ v ∈ P.image g, ‖v‖ = 1 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    have := hin p hp p hp
    rw [real_inner_self_eq_norm_sq, sub_self, norm_zero] at this
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    simpa using this
  have h3 := orth_ge (P.image g) hunit
  have h4 : 2 * nonOrthNum (P.image g) = nonUnit2 P := by
    rw [two_mul_nonOrthNum]
    refine dnum_image hg.injOn fun p hp q hq _ => ?_
    rw [hin p hp q hq]
    exact (distM_ne_zero (P := P) ⟨p, hp⟩ ⟨q, hq⟩).symm
  rw [Finset.card_image_of_injective _ hg] at h3
  omega

/-- **Case 2**, dimension of the kernel: `dim ker M ≥ n − d − 2`. -/
lemma finrank_ker [FiniteDimensional ℝ E] (P : Finset E) :
    #P ≤ finrank ℝ (kerOn (distM P) Finset.univ) + finrank ℝ E + 2 := by
  let Φ : (P → ℝ) →ₗ[ℝ] ℝ × E × ℝ :=
    Fintype.linearCombination ℝ fun p : P => ((1 : ℝ), (p : E), ‖(p : E)‖ ^ 2)
  have hle : LinearMap.ker Φ ≤ kerOn (distM P) Finset.univ := by
    intro x hx
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hx
    have h1 : ∑ q, x q = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hx
    have h2 : ∑ q, x q • (q : E) = 0 := by
      simpa [Prod.fst_sum, Prod.snd_sum] using congrArg (fun t => t.2.1) hx
    have h3 : ∑ q, x q * ‖(q : E)‖ ^ 2 = 0 := by
      simpa [Prod.snd_sum] using congrArg (fun t => t.2.2) hx
    refine ⟨fun p => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
    have e : ∀ q : P, distM P p q * x q = x q * (1 - ‖(p : E)‖ ^ 2)
        + 2 * inner ℝ (p : E) (x q • (q : E)) - x q * ‖(q : E)‖ ^ 2 := by
      intro q
      rw [distM, norm_sub_sq_real, real_inner_smul_right]
      ring
    rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum, h1, h2, h3]
    simp
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := Submodule.finrank_le (LinearMap.range Φ)
  have h3 := Submodule.finrank_mono hle
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h1 h2
  omega

/-- The two cases of §4 together: either the points lie on a sphere of radius `1/√2`, or
`e ≥ 2n − 2d − 3` (doubled here: `4n ≤ 2e + 4d + 6`), unless `n ≤ d + 2`. -/
theorem sphere_or_bound [FiniteDimensional ℝ E] (P : Finset E) :
    (∃ c : E, ∀ p ∈ P, ‖p - c‖ ^ 2 = 1 / 2) ∨ #P ≤ finrank ℝ E + 2 ∨
      4 * #P ≤ nonUnit2 P + 4 * finrank ℝ E + 6 := by
  by_cases hcase : ∃ y : P → ℝ, (∀ p, ∑ q, distM P p q * y q = 0) ∧ ∑ q, y q ≠ 0
  · obtain ⟨y, hy, hs⟩ := hcase
    exact Or.inl (sphere_of_ker hy hs)
  · right
    push Not at hcase
    have hdim := finrank_ker P
    have hb := closed_bound (M := distM P)
      (fun p q => by rw [distM, distM, norm_sub_rev])
      (fun p => by simp [distM])
      (fun p q hpq => by
        have : 0 < ‖(p : E) - q‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hpq (Subtype.ext e))
        have : 0 < ‖(p : E) - q‖ ^ 2 := by positivity
        rw [distM]
        linarith)
      hcase Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    rw [deg2_distM] at hb
    rcases hb with hb | hb
    · left
      rw [hb, finrank_bot] at hdim
      omega
    · right
      omega

/-- **Upper bound** of Theorem 1: `f_d(n) ≤ C(n,2) − 4n + 7d` in the band. -/
theorem unitDistNum_le [FiniteDimensional ℝ E] (P : Finset E) (hd : 3 ≤ finrank ℝ E)
    (h1 : 2 * finrank ℝ E ≤ #P) (h2 : 2 * #P + 3 ≤ 5 * finrank ℝ E) :
    unitDistNum P + 4 * #P ≤ (#P).choose 2 + 7 * finrank ℝ E := by
  have h := unitDistNum_add P
  rcases sphere_or_bound P with ⟨c, hc⟩ | h' | h'
  · have := sphere_bound hc
    omega
  · omega
  · omega

/-- **Sphere**: if moreover `2n ≤ 5d − 4`, a set attaining the bound lies on a sphere of radius
`1/√2`. -/
theorem sphere_of_extremal [FiniteDimensional ℝ E] (P : Finset E) (hd : 3 ≤ finrank ℝ E)
    (h1 : 2 * finrank ℝ E ≤ #P) (h2 : 2 * #P + 4 ≤ 5 * finrank ℝ E)
    (hP : (#P).choose 2 + 7 * finrank ℝ E ≤ unitDistNum P + 4 * #P) :
    ∃ c : E, ∀ p ∈ P, dist p c = 1 / √2 := by
  have h := unitDistNum_add P
  rcases sphere_or_bound P with ⟨c, hc⟩ | h' | h'
  · refine ⟨c, fun p hp => ?_⟩
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (p - c)), hc p hp, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  · omega
  · omega

end Erdos1085
