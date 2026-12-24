module

public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming
public import Succinct.LinearAlgebra

public section

noncomputable section

namespace SuccinctProofs

section Hamming
variable {F : Type*} [Field F]
variable [DecidableEq F]  -- needed so `x i ≠ 0` is a decidable predicate
variable {n : ℕ}

/-- Hamming weight (ℓ₀ "norm") of a vector `x : F^n`, aligned with Mathlib's `hammingNorm`. -/
abbrev weightVec (x : Vec F n) : ℕ :=
  hammingNorm x

scoped notation "∥" x "∥₀" => weightVec x

/-- Hamming distance equals the Hamming norm of the difference. -/
lemma hammingDist_eq_hammingNorm_sub {ι : Type*} [Fintype ι] {A : Type*}
    [AddGroup A] [DecidableEq A] (x y : ι → A) :
    hammingDist x y = hammingNorm (x - y) := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]

/-- **Definiteness** -/
lemma weightVec_eq_zero_iff (x : Fin n → F) :
    ∥x∥₀ = 0 ↔ x = 0 :=
  hammingNorm_eq_zero

/-- **0-homogeneity (invariance under nonzero scaling)**:
    for `a ≠ 0`, `weightVec (a • x) = weightVec x`. -/
lemma weightVec_smul_of_ne_zero (a : F) (x : Vec F n) (ha : a ≠ 0) :
    ∥a • x∥₀ = ∥x∥₀ := by
  simp [hammingNorm, ha]

@[simp] lemma weightVec_zero {n : ℕ} :
    ∥(0 : Vec F n)∥₀ = 0 :=
  hammingNorm_zero

/-- Triangle inequality for Hamming weight, using Mathlib's Hamming distance. -/
lemma weightVec_triangle (x y : Vec F n) :
    ∥x + y∥₀ ≤ ∥x∥₀ + ∥y∥₀ := by
  have h := hammingDist_triangle_right x (-y) 0
  rw [hammingDist_zero_right, hammingDist_zero_right, hammingDist_eq_hammingNorm_sub,
    sub_neg_eq_add] at h
  simpa only [hammingNorm, Pi.neg_apply, ne_eq, neg_eq_zero] using h

/-- Weight (ℓ₀ "norm") of a set of vectors:
    the minimum Hamming weight of any element, in `WithTop ℕ`
    so that empty sets give `⊤`. -/
@[expose]
def weightSet (S : Set (Vec F n)) : WithTop ℕ :=
  sInf { w : WithTop ℕ | ∃ x ∈ S, w = ∥x∥₀ }

scoped notation "∥" S "∥ₛ" => weightSet S

-- point-set difference: { x - y | y ∈ S }
@[expose]
def vecDiff (x : Vec F n) (S : Set (Vec F n)) : Set (Vec F n) :=
  { z | ∃ y ∈ S, z = fun i => x i - y i }

scoped infixl:70 " -ₛ " => vecDiff

-- The main identity:
lemma weightSet_vecDiff_eq_sInf
    (x : Vec F n) (S : Set (Vec F n)) :
    ∥x -ₛ S∥ₛ
      =
    sInf { w : WithTop ℕ | ∃ y ∈ S, w = ∥x - y∥₀ } := by
  unfold weightSet vecDiff
  simp [Pi.sub_def]

end Hamming
end SuccinctProofs
