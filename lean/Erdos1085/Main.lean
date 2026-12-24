/-
Erdős 1085 · final statements.

* `erdos_1085_main`: the full Theorem 1 as stated in the paper.
* `erdos_1085_band`: Theorem 1 for the `f` of Formal Conjectures, subtraction-free:
  `f d n + 4n = C(n,2) + 7d` if `3 ≤ d`, `2d ≤ n` and `2n + 3 ≤ 5d`.
* `erdos_1085_band_real`: the same statement with the formulas of the paper, in ℝ.
* `erdos_1085_band_int`: the equality in ℤ.
* `erdos_1085_band_isGreatest`: without suprema, a bound for every set and a set attaining it.
* `erdos_1085_sphere`: extremal sets lie on a sphere of radius `1/√2` if `2n ≤ 5d − 4`.
* `orth_lemma`, `orth_lemma_eq`: Lemma 2.

This is a finite range of Erdős Problem 1085. The general problem remains open.
-/
import Erdos1085.Defs
import Erdos1085.Orthogonal
import Erdos1085.UpperBound
import Erdos1085.LowerBound

open scoped Finset
open Module (finrank)

namespace Erdos1085

/-- **Lemma 2 (`orth`), inequality**: among `n` distinct unit vectors of `ℝ^r` there are at least
`4n − 7r` nonorthogonal pairs, for all `n` and `r`. -/
theorem orth_lemma (r n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin r))) (hn : #V = n)
    (hV : ∀ v ∈ V, ‖v‖ = 1) : 4 * (n : ℤ) - 7 * r ≤ nonOrthNum V := by
  have h := orth_ge V hV
  rw [finrank_euclideanSpace_fin, hn] at h
  omega

/-- **Lemma 2 (`orth`), equality**: attained if `2r ≤ n ≤ 2r + 2⌊r/2⌋`. -/
theorem orth_lemma_eq (r n : ℕ) (h1 : 2 * r ≤ n) (h2 : n ≤ 2 * r + 2 * (r / 2)) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin r)), #V = n ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (nonOrthNum V : ℤ) = 4 * n - 7 * r := by
  obtain ⟨V, a, b, c⟩ := orth_eq r n h1 h2
  exact ⟨V, b, a, by omega⟩

/-- Trivial bound: at most all pairs. -/
lemma unitDistNum_le_choose {X : Type*} [MetricSpace X] (s : Finset X) :
    unitDistNum s ≤ (#s).choose 2 := by
  have h1 := two_mul_unitDistNum s
  have h2 := dnum_add_dnum_not (fun v w : X => dist v w = 1) s
  omega

/-- The supremum defining `f d n` is bounded, and every set of `n` points stays below it. -/
lemma unitDistNum_le_f {d n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : #s = n) :
    unitDistNum s ≤ f d n := by
  have hb : BddAbove (Set.range fun s : Finset (EuclideanSpace ℝ (Fin d)) =>
      ⨆ (_ : #s = n), unitDistNum s) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ciSup_le' fun ht => ht ▸ unitDistNum_le_choose t
  refine le_trans ?_ (le_ciSup hb s)
  simp [hs]

/-- An upper bound for all sets of `n` points is an upper bound for `f d n`. -/
lemma f_le {d n m : ℕ}
    (h : ∀ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n → unitDistNum s ≤ m) : f d n ≤ m :=
  ciSup_le' fun s => ciSup_le' fun hs => h s hs

/-- **Theorem 1, upper bound** for every set of `n` points of `ℝ^d`. -/
theorem erdos_1085_band_upper (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : 2 * n + 3 ≤ 5 * d)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : #s = n) :
    unitDistNum s + 4 * n ≤ n.choose 2 + 7 * d := by
  have h := unitDistNum_le s
  rw [finrank_euclideanSpace_fin, hs] at h
  exact h hd h1 h2

/-- **Theorem 1, lower bound**: some set of `n` points of `ℝ^d` attains the value. -/
theorem erdos_1085_band_lower (d n : ℕ) (_hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : 2 * n + 3 ≤ 5 * d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧
      unitDistNum s + 4 * n = n.choose 2 + 7 * d :=
  exists_points d n h1 (by omega)

/-- **Theorem 1** (subtraction-free), for the `f` of Formal Conjectures. -/
theorem erdos_1085_band (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : 2 * n + 3 ≤ 5 * d) :
    f d n + 4 * n = n.choose 2 + 7 * d := by
  obtain ⟨s, hs, he⟩ := erdos_1085_band_lower d n hd h1 h2
  have hl := unitDistNum_le_f s hs
  have hu : f d n ≤ unitDistNum s := f_le fun t ht => by
    have := erdos_1085_band_upper d n hd h1 h2 t ht
    omega
  omega

/-- **Theorem 1** with the equality in ℤ. -/
theorem erdos_1085_band_int (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : 2 * n + 3 ≤ 5 * d) :
    (f d n : ℤ) = (n.choose 2 : ℤ) - 4 * n + 7 * d := by
  have := erdos_1085_band d n hd h1 h2
  omega

/-- **Theorem 1**, written as in the paper: `d ≥ 3`, `2d ≤ n ≤ (5d − 3)/2`,
`f_d(n) = C(n,2) − 4n + 7d`. -/
theorem erdos_1085_band_real (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n)
    (h2 : (n : ℝ) ≤ (5 * d - 3) / 2) :
    (f d n : ℝ) = (n.choose 2 : ℝ) - 4 * n + 7 * d := by
  have h2' : 2 * n + 3 ≤ 5 * d := by
    have : (2 * n + 3 : ℝ) ≤ 5 * d := by linarith
    exact_mod_cast this
  have h := erdos_1085_band_int d n hd h1 h2'
  exact_mod_cast h

/-- **Theorem 1** without suprema: `C(n,2) − 4n + 7d` is the maximum number of unit distances among
`n` points of `ℝ^d`. -/
theorem erdos_1085_band_isGreatest (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n)
    (h2 : 2 * n + 3 ≤ 5 * d) :
    IsGreatest {m : ℤ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n ∧ (unitDistNum s : ℤ) = m}
      ((n.choose 2 : ℤ) - 4 * n + 7 * d) := by
  constructor
  · obtain ⟨s, hs, he⟩ := erdos_1085_band_lower d n hd h1 h2
    exact ⟨s, hs, by omega⟩
  · rintro _ ⟨s, hs, rfl⟩
    have := erdos_1085_band_upper d n hd h1 h2 s hs
    omega

/-- **Theorem 1, sphere**: if moreover `2n ≤ 5d − 4`, every extremal set lies on a sphere of radius
`1/√2`. -/
theorem erdos_1085_sphere (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : 2 * n + 4 ≤ 5 * d)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : #s = n) (hext : unitDistNum s = f d n) :
    ∃ c : EuclideanSpace ℝ (Fin d), (s : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.sphere c (1 / √2) := by
  have h := erdos_1085_band d n hd h1 (by omega)
  obtain ⟨c, hc⟩ := sphere_of_extremal s (by rwa [finrank_euclideanSpace_fin])
    (by rwa [finrank_euclideanSpace_fin, hs]) (by rwa [finrank_euclideanSpace_fin, hs])
    (by rw [finrank_euclideanSpace_fin, hs, hext, h])
  exact ⟨c, fun p hp => hc p hp⟩

/-- **Full Theorem 1**, as stated in the paper: the value of `f_d(n)` and, if moreover
`2n ≤ 5d − 4`, every extremal set on a sphere of radius `1/√2`. -/
theorem erdos_1085_main (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : (n : ℝ) ≤ (5 * d - 3) / 2) :
    (f d n : ℝ) = (n.choose 2 : ℝ) - 4 * n + 7 * d ∧
    (2 * (n : ℝ) ≤ 5 * d - 4 → ∀ s : Finset (EuclideanSpace ℝ (Fin d)), #s = n →
      unitDistNum s = f d n → ∃ c : EuclideanSpace ℝ (Fin d),
        (s : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere c (1 / √2)) := by
  refine ⟨erdos_1085_band_real d n hd h1 h2, fun h3 s hs he => ?_⟩
  have h3' : 2 * n + 4 ≤ 5 * d := by
    have : (2 * n + 4 : ℝ) ≤ 5 * d := by linarith
    exact_mod_cast this
  exact erdos_1085_sphere d n hd h1 h3' s hs he

/-! Values of the table in the paper, as a check that the hypotheses are not vacuous. -/

example : f 5 11 = 46 := by
  have := erdos_1085_band 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at this
  omega

example : f 7 16 = 105 ∧ f 8 18 = 137 ∧ f 9 21 = 189 ∧ f 10 23 = 231 ∧ f 11 26 = 298 := by
  have a := erdos_1085_band 7 16 (by norm_num) (by norm_num) (by norm_num)
  have b := erdos_1085_band 8 18 (by norm_num) (by norm_num) (by norm_num)
  have c := erdos_1085_band 9 21 (by norm_num) (by norm_num) (by norm_num)
  have e := erdos_1085_band 10 23 (by norm_num) (by norm_num) (by norm_num)
  have g := erdos_1085_band 11 26 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at a b c e g
  omega

end Erdos1085
