module

public import Succinct.Fri.Recursive

public section

noncomputable section
open scoped ENNReal

namespace SuccinctProofs

variable (F : Type*) [Field F] [DecidableEq F] [Fintype F]

/-- The two-column Reed-Solomon challenge code with all rows `(1, α)`. -/
@[expose]
def friFieldGenerator : Mat F (Fintype.card F) 2 :=
  fun r => ![1, (Fintype.equivFin F).symm r]

/-- Every nonzero affine polynomial vanishes at at most one field element, so `friFieldGenerator F`
is an injective encoder of distance at least `|F| - 1`. -/
theorem friFieldGenerator_distance :
    codeHasDistanceAtLeast (friFieldGenerator F) (Fintype.card F - 1) := by
  let G := friFieldGenerator F
  have hdist : ∀ x : Vec F 2, x ≠ 0 → Fintype.card F - 1 ≤ hammingNorm (Matrix.mulVec G x) := by
    intro x hx
    have hzeros : (Finset.univ.filter fun r => Matrix.mulVec G x r = 0).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro r hr s hs
      have hr₀ : x 0 + (Fintype.equivFin F).symm r * x 1 = 0 := by
        simpa [G, friFieldGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          (Finset.mem_filter.mp hr).2
      have hs₀ : x 0 + (Fintype.equivFin F).symm s * x 1 = 0 := by
        simpa [G, friFieldGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          (Finset.mem_filter.mp hs).2
      have hx₁ : x 1 ≠ 0 := by
        intro hz
        have hx₀ : x 0 = 0 := by simpa [hz] using hr₀
        apply hx
        funext i
        fin_cases i <;> assumption
      apply (Fintype.equivFin F).symm.injective
      apply mul_right_cancel₀ hx₁
      linear_combination hr₀ - hs₀
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Fintype.card F))))
      (fun r => Matrix.mulVec G x r = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    simp only [hammingNorm, ne_eq]
    omega
  have hinj : Function.Injective G.mulVec := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hw := hdist (x - y) hsub
    have hzero : Matrix.mulVec G (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    rw [hzero, hammingNorm_zero] at hw
    omega
  exact codeHasDistanceAtLeast_of_injective hinj hdist

theorem friFieldGenerator_error :
    1 - ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) / Fintype.card F =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hm : 0 < Fintype.card F := Fintype.card_pos
  have heq : (1 - ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) =
      ((Fintype.card F - (Fintype.card F - 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
    rw [ENNReal.natCast_sub (Fintype.card F) (Fintype.card F - 1), ENNReal.sub_div (by intros; exact_mod_cast hm.ne')]
    simp [ENNReal.div_self, hm.ne']
  rw [heq, show Fintype.card F - (Fintype.card F - 1) = 1 by omega, Nat.cast_one]

end SuccinctProofs
