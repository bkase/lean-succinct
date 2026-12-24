module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Module.Submodule.Basic
public import Succinct.LinearAlgebra
public import Succinct.Codes.Core
public import Succinct.Codes.Hamming

public section

noncomputable section

namespace SuccinctProofs

/-! ## Subspace Distance Theory (§3.2.3) - Proved Lemmas

This file contains lemmas proved by Aristotle:
- `unique_decoding_radius`: Uniqueness of decomposition within decoding radius
- `subspace_distance_contradiction`: Contradiction for linearly dependent rows

Project IDs:
- unique_decoding_radius: 7ae47fa0-e2b9-418f-82c9-ad0f85879527
- subspace_distance_contradiction: 16f2d5b3-0988-48f8-8fa3-d1149da3e57d
-/

section Definitions

variable {F : Type*} [Field F] [DecidableEq F]
variable {k n m : ℕ}

/-- Minimum Hamming distance of a linear subspace `V`, matching `Code.minDist` /
`Cslib.Code.minDist` (returns `⊤` for the zero subspace). -/
@[expose]
def subspaceDistance (V : Submodule F (Vec F k)) : ℕ∞ :=
  ⨅ x ∈ (V : Set (Vec F k)), ⨅ y ∈ (V : Set (Vec F k)), ⨅ _ : x ≠ y, (hammingDist x y : ℕ∞)

scoped notation "∥" V "∥ₛ₀" => subspaceDistance V

lemma le_subspaceDistance_iff (V : Submodule F (Vec F k)) {d : ℕ∞} :
    d ≤ subspaceDistance V ↔ ∀ x ∈ V, x ≠ 0 → d ≤ (hammingNorm x : ℕ∞) := by
  simp only [subspaceDistance, le_iInf_iff, SetLike.mem_coe]
  refine ⟨fun h x hx hx0 => by simpa [hammingDist_zero_right] using h x hx 0 V.zero_mem hx0,
    fun h x hx y hy hxy => ?_⟩
  rw [hammingDist_eq_hammingNorm_sub]
  exact h (x - y) (V.sub_mem hx hy) (sub_ne_zero.mpr hxy)

lemma subspaceDistance_le_hammingNorm (V : Submodule F (Vec F k)) {x : Vec F k}
    (hx : x ∈ V) (hx0 : x ≠ 0) :
    subspaceDistance V ≤ (hammingNorm x : ℕ∞) :=
  (le_subspaceDistance_iff V).mp le_rfl x hx hx0

/-- Number of nonzero rows in a matrix, expressed as Mathlib's `hammingNorm` on rows. -/
@[expose]
def nonZeroRows (X : Mat F k n) : ℕ :=
  hammingNorm (fun i : Fin k => X i)

/-- Column of a matrix -/
@[expose]
def col (A : Mat F k n) (j : Fin n) : Vec F k :=
  fun i => A i j

lemma nonZeroRows_sub_eq_hammingDist (X Y : Mat F k n) :
    nonZeroRows (X - Y) = hammingDist (fun i : Fin k => X i) (fun i : Fin k => Y i) := by
  simp only [nonZeroRows, hammingNorm, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  change (X i - Y i ≠ 0) ↔ X i ≠ Y i
  exact sub_ne_zero

/-- `q`-close to subspace: there exists `Y` with all columns in `V` differing from `X` in at most
`q` rows. -/
@[expose]
def qCloseToSubspace (X : Mat F k n) (V : Submodule F (Vec F k)) (q : ℕ) : Prop :=
  ∃ Y : Mat F k n,
    (∀ j : Fin n, col Y j ∈ V) ∧
    hammingDist (fun i : Fin k => X i) (fun i : Fin k => Y i) ≤ q

/-- Generator matrix `G` encodes injectively into a linear code of minimum distance at least `d`. -/
@[expose]
def codeHasDistanceAtLeast (G : Mat F m n) (d : ℕ) : Prop :=
  Function.Injective G.mulVec ∧
    ((d : ℕ∞) ≤ subspaceDistance (LinearMap.range G.mulVecLin))

lemma codeHasDistanceAtLeast.le_hammingNorm {G : Mat F m n} {d : ℕ}
    (hG : codeHasDistanceAtLeast G d) (x : Vec F n) (hx : x ≠ 0) :
    d ≤ hammingNorm (Matrix.mulVec G x) := by
  have hne : Matrix.mulVec G x ≠ 0 := by
    intro hz
    exact hx (hG.1 (hz.trans (Matrix.mulVec_zero G).symm))
  have hmem : Matrix.mulVec G x ∈ LinearMap.range G.mulVecLin := ⟨x, rfl⟩
  exact Nat.cast_le.mp ((le_subspaceDistance_iff _).mp hG.2 _ hmem hne)

lemma codeHasDistanceAtLeast_of_injective {G : Mat F m n} {d : ℕ}
    (hinj : Function.Injective G.mulVec)
    (hdist : ∀ x : Vec F n, x ≠ 0 → d ≤ hammingNorm (Matrix.mulVec G x)) :
    codeHasDistanceAtLeast G d := by
  refine ⟨hinj, (le_subspaceDistance_iff _).mpr ?_⟩
  rintro _ ⟨x, rfl⟩ hne
  have hx : x ≠ 0 := by
    intro hx0
    apply hne
    simpa [hx0] using Matrix.mulVec_zero G
  exact Nat.cast_le.mpr (hdist x hx)

end Definitions


section NonZeroRowsBounds

variable {F : Type*} [Field F] [DecidableEq F]
variable {k n : ℕ}

/-- The nonzero rows of a matrix difference are bounded by the sum of nonzero rows.

PROVED by Aristotle (project: b87e6e08-15f3-4bbd-8abc-dc41a7e8a5d7).

Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun> -/
lemma nonZeroRows_sub_le_add (A B : Mat F k n) :
    nonZeroRows (A - B) ≤ nonZeroRows A + nonZeroRows B := by
  rw [nonZeroRows_sub_eq_hammingDist]
  simpa only [nonZeroRows, hammingDist_zero_right] using
    hammingDist_triangle_right (fun i : Fin k => A i) (fun i : Fin k => B i) 0

end NonZeroRowsBounds


section SubspaceDistanceHelpers

variable {F : Type*} [Field F] [DecidableEq F]
variable {k n : ℕ}

/-- Weight of a column is bounded by number of nonzero rows.

PROVED by Aristotle (project: 5d9cfdef-870a-4a9d-bf77-4caa51ffd842).

Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun> -/
lemma col_weight_le_nonZeroRows (M : Mat F k n) (j : Fin n) :
    weightVec (col M j) ≤ nonZeroRows M := by
  unfold weightVec nonZeroRows col
  exact hammingNorm_comp_le_hammingNorm (fun _ (r : Fin n → F) => r j) (fun _ => rfl)

/-- If all columns of M are in V and have weight < subspace distance, then M = 0.

PROVED by Aristotle (project: 5d9cfdef-870a-4a9d-bf77-4caa51ffd842).

Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun> -/
lemma matrix_zero_from_subspace_distance
    (V : Submodule F (Vec F k))
    (M : Mat F k n)
    (h_cols_in_V : ∀ j : Fin n, col M j ∈ V)
    (h_weight_bound : ∀ j : Fin n, (weightVec (col M j) : WithTop ℕ) < subspaceDistance V) :
    M = 0 := by
  have h_all_zero_cols : ∀ j, col M j = 0 := by
    intro j
    by_contra h_nonzero_col
    have h_weight_ge_subspaceDistance : subspaceDistance V ≤ weightVec (col M j) :=
      subspaceDistance_le_hammingNorm V (h_cols_in_V j) h_nonzero_col
    exact not_lt_of_ge h_weight_ge_subspaceDistance (h_weight_bound j)
  exact funext fun i => funext fun j => congr_fun (h_all_zero_cols j) i

end SubspaceDistanceHelpers


section UniqueDecodingRadius

variable {F : Type*} [Field F] [DecidableEq F]
variable {k n : ℕ}

/-- **Lemma**: Unique Decoding Radius

Let V ⊆ F^k be a subspace with distance d'.
Let X ∈ F^{k×n}.
If X is q-close to V with q < d'/2, then there exist unique
matrices Y, Ξ ∈ F^{k×n} such that:
1. X = Y + Ξ
2. The columns of Y are in V
3. Ξ has at most q nonzero rows

PROVED by Aristotle (project: 7ae47fa0-e2b9-418f-82c9-ad0f85879527).

Proof sketch:
- Existence: By definition of q-close
- Uniqueness: If X = Y₁ + Ξ₁ = Y₂ + Ξ₂, then Y₁ - Y₂ = Ξ₂ - Ξ₁
- Left side is in V (columns in V), right side has < d' nonzero rows
- By subspace distance property, both sides must be 0
- Therefore Y₁ = Y₂ and Ξ₁ = Ξ₂
This is the unique-split step from §3.2.3 proof part two
(`xᵢ = yᵢ + ξᵢ` inside the decoding radius). -/
lemma unique_decoding_radius
    (V : Submodule F (Vec F k))
    (X : Mat F k n)
    (q : ℕ)
    (h_close : qCloseToSubspace X V q)
    (h_dist : ∥V∥ₛ₀ > (2 * q : ℕ))
    (hd' : ∥V∥ₛ₀ ≠ ⊤) :
    ∃! Y : Mat F k n,
      (∃ Ξ : Mat F k n,
        X = Y + Ξ ∧
        (∀ j : Fin n, col Y j ∈ V) ∧
        nonZeroRows Ξ ≤ q) := by
  rcases h_close with ⟨Y, hY, hdist⟩
  have hY2 : nonZeroRows (X - Y) ≤ q := by
    rwa [nonZeroRows_sub_eq_hammingDist]
  refine' ⟨Y, ⟨X - Y, ?_, hY, hY2⟩, ?_⟩
  · simp
  · intro Y' hY'
    rcases hY' with ⟨Ξ', h_eq, hY'_in_V, h_Ξ'_rows⟩
    have h_diff : nonZeroRows (Y' - Y) ≤ 2 * q := by
      have h_Y'_eq : Y' = X - Ξ' := by rw [h_eq]; abel
      have h_diff_eq : Y' - Y = (X - Y) - Ξ' := by rw [h_Y'_eq]; abel
      calc nonZeroRows (Y' - Y)
          = nonZeroRows ((X - Y) - Ξ') := by rw [h_diff_eq]
        _ ≤ nonZeroRows (X - Y) + nonZeroRows Ξ' := nonZeroRows_sub_le_add _ _
        _ ≤ q + q := Nat.add_le_add hY2 h_Ξ'_rows
        _ = 2 * q := by ring
    have h_zero : Y' - Y = 0 := by
      have h_cols_diff_in_V : ∀ j : Fin n, col (Y' - Y) j ∈ V := by
        intro j
        have h1 : col (Y' - Y) j = col Y' j - col Y j := by
          ext i; simp [col, Matrix.sub_apply]
        rw [h1]
        exact V.sub_mem (hY'_in_V j) (hY j)
      have h_weight_bound : ∀ j : Fin n, (weightVec (col (Y' - Y) j) : ℕ∞) < subspaceDistance V := by
        intro j
        have h_col_weight := col_weight_le_nonZeroRows (Y' - Y) j
        have h_le : (weightVec (col (Y' - Y) j) : ℕ∞) ≤ (2 * q : ℕ) := by
          exact_mod_cast h_col_weight.trans h_diff
        exact h_le.trans_lt h_dist
      exact matrix_zero_from_subspace_distance V (Y' - Y) h_cols_diff_in_V h_weight_bound
    exact sub_eq_zero.mp h_zero

end UniqueDecodingRadius


section SubspaceDistanceContradiction

variable {F : Type*} [Field F] [DecidableEq F]
variable {m : ℕ}

/-- **Lemma**: Subspace Distance Contradiction

Let G ∈ F^{m×2} with distance d.
Let R ⊆ {1, ..., m} with |R| > m - d.
If there exist scalars Y₁, Y₂ ∈ F, not both zero, such that for all r ∈ R:
  G_{r1}Y₁ + G_{r2}Y₂ = 0
This contradicts the distance property.

PROVED by Aristotle (project: 16f2d5b3-0988-48f8-8fa3-d1149da3e57d).

Proof sketch:
- Assume such Y₁, Y₂ exist, not both zero
- Let Y = (Y₁, Y₂) ∈ F², which is nonzero
- For all r ∈ R: (GY)_r = G_{r1}Y₁ + G_{r2}Y₂ = 0
- So GY has at least |R| zero coordinates
- Weight of GY ≤ m - |R| < m - (m - d) = d
- But G has distance d, so any nonzero codeword has weight ≥ d
- Contradiction: GY is nonzero but has weight < d
This is the final contradiction step in §3.2.3 proof part two
(the case `|R| > m - d` cannot happen). -/
lemma subspace_distance_contradiction
    (G : Mat F m 2) (d : ℕ)
    (h_dist : codeHasDistanceAtLeast G d)
    (R : Finset (Fin m))
    (hR : R.card > m - d)
    (Y₁ Y₂ : F)
    (hY : Y₁ ≠ 0 ∨ Y₂ ≠ 0)
    (h_zero : ∀ r ∈ R, G r 0 * Y₁ + G r 1 * Y₂ = 0) :
    False := by
  let x : Vec F 2 := fun i => if i = 0 then Y₁ else Y₂
  have hx_ne_zero : x ≠ 0 := by
    intro h_zero_x
    have h1 : x 0 = 0 := by simp [h_zero_x]
    have h2 : x 1 = 0 := by simp [h_zero_x]
    simp [x] at h1 h2
    rcases hY with hY₁ | hY₂
    · contradiction
    · contradiction
  have h_zeros : ∀ r ∈ R, (Matrix.mulVec G x) r = 0 := by
    intro r hr
    simp [Matrix.mulVec, dotProduct, x]
    exact h_zero r hr
  have h_weight : hammingNorm (Matrix.mulVec G x) ≤ m - R.card := by
    have h_support_le : (Finset.univ.filter (fun i => (Matrix.mulVec G x) i ≠ 0)).card ≤ Rᶜ.card := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_compl]
      intro hR
      exact hi (h_zeros i hR)
    calc hammingNorm (Matrix.mulVec G x)
        ≤ Rᶜ.card := h_support_le
      _ = Fintype.card (Fin m) - R.card := Finset.card_compl R
      _ = m - R.card := by simp
  have h_dist' := h_dist.le_hammingNorm x hx_ne_zero
  have h_R_le_m : R.card ≤ m := by
    calc R.card ≤ Fintype.card (Fin m) := Finset.card_le_univ R
      _ = m := Fintype.card_fin m
  have h_lt : m - R.card < d := by
    by_cases hd : d ≤ m
    · have h1 : R.card + (m - R.card) = m := Nat.add_sub_cancel' h_R_le_m
      have h2 : R.card > m - d := hR
      omega
    · push Not at hd
      calc m - R.card ≤ m := Nat.sub_le m R.card
        _ < d := hd
  omega

end SubspaceDistanceContradiction

end SuccinctProofs
