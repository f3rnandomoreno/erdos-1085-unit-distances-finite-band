import Erdos1085

/-! Theorem 1 stated with Mathlib notions only, counting **ordered** pairs at distance one (twice the
number of unordered pairs). It does not mention `unitDistNum` or `f`, so the statement can be read
without trusting the definitions of this project. -/

open Finset

theorem erdos_1085_band_mathlib (d n : ℕ) (hd : 3 ≤ d) (h1 : 2 * d ≤ n) (h2 : 2 * n + 3 ≤ 5 * d) :
    IsGreatest {m : ℤ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)), s.card = n ∧
        m = ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card}
      (2 * ((n.choose 2 : ℤ) - 4 * n + 7 * d)) := by
  have key : ∀ s : Finset (EuclideanSpace ℝ (Fin d)),
      ((s ×ˢ s).filter (fun p => dist p.1 p.2 = 1)).card = 2 * Erdos1085.unitDistNum s := by
    intro s
    rw [Erdos1085.two_mul_unitDistNum, Erdos1085.dnum_eq_card]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩
      exact ⟨⟨ha, hb, fun e => by simp [e] at h⟩, h⟩
    · rintro ⟨⟨ha, hb, _⟩, h⟩
      exact ⟨⟨ha, hb⟩, h⟩
  have H := Erdos1085.erdos_1085_band_isGreatest d n hd h1 h2
  constructor
  · obtain ⟨s, hs, he⟩ := H.1
    exact ⟨s, hs, by rw [key]; push_cast; omega⟩
  · rintro _ ⟨s, hs, rfl⟩
    have := H.2 ⟨s, hs, rfl⟩
    rw [key]; push_cast; omega

#check @erdos_1085_band_mathlib
#print axioms erdos_1085_band_mathlib
