module

public import Mathlib.Data.Fintype.Card
public import Succinct.Codes.Core
public import Succinct.Codes.Distance
public import Succinct.Codes.Hamming
public import Succinct.Codes.HadamardCore
public import Succinct.Codes.Aristotle.HadamardDistanceBridgeGated

public section

noncomputable section
open scoped BigOperators

namespace SuccinctProofs

/-! ### Hadamard Code Distance (§2.2.2)

The Hadamard code has distance `|F|^n - |F|^(n-1)`.

This file completes the proof using Mathlib's cardinality and linear-algebra
lemmas together with the helper lemmas from `HadamardDistanceBridgeGated`.
-/

section HadamardDistance

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {n : ℕ}

/-- All tuples of length `n` over `F`.
    This is the indexing set for the Hadamard encoding. -/
@[expose]
def allTuples (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (Fin n → F) :=
  Finset.univ

/-- The set of all tuples that have zero dot product with `x`.
    This is the kernel of the linear functional `y ↦ ⟨y, x⟩`. -/
@[expose]
def zeroDotProductSet (x : Vec F n) : Finset (Fin n → F) :=
  {y ∈ allTuples F n | ∑ i : Fin n, y i * x i = 0}

/-- The set of all tuples that have nonzero dot product with `x`. -/
@[expose]
def nonzeroDotProductSet (x : Vec F n) : Finset (Fin n → F) :=
  {y ∈ allTuples F n | ∑ i : Fin n, y i * x i ≠ 0}

/-- **Helper**: The encoding at index `i` equals the dot product with tuple `i`. -/
lemma encode_hadamardCode_eq_dotProduct (x : Vec F n)
    (i : Fin (Fintype.card (Fin n → F))) :
    (hadamardCode (F := F) (n := n) ⇀ₑ x) i =
      ∑ j : Fin n, (tupleEnum (F := F) (n := n) i) j * x j := by
  simp [encode, hadamardCode, Matrix.mulVec, dotProduct, tupleEnum]

/-- **Helper**: The set of tuples with nonzero dot product is the complement
    of the set with zero dot product. -/
lemma nonzero_dotProduct_set_eq_compl (x : Vec F n) :
    {y : Fin n → F | ∑ i : Fin n, y i * x i ≠ 0} =
      Set.univ \ {y : Fin n → F | ∑ i : Fin n, y i * x i = 0} := by
  ext y
  simp

/-- **Helper**: `Fintype.card` of a subtype equals the cardinality of the
corresponding filtered `Finset`. -/
lemma Fintype.card_subtype_eq_finset_card {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Fintype.card {a : α // p a} = (Finset.univ.filter p).card := by
  simp [Fintype.card_subtype]

/-- **Helper**: The set of indices where the encoding is nonzero is equivalent
    to the set of tuples with nonzero dot product. -/
def nonzero_encode_indices_equiv_nonzero_dotProduct_tuples (x : Vec F n) :
    {i : Fin (Fintype.card (Fin n → F)) |
        (hadamardCode (F := F) (n := n) ⇀ₑ x) i ≠ 0} ≃
      {y : Fin n → F | ∑ j : Fin n, y j * x j ≠ 0} := by
  classical
  let e : Fin (Fintype.card (Fin n → F)) ≃ (Fin n → F) :=
    (Fintype.equivFin (Fin n → F)).symm
  refine Equiv.subtypeEquiv e ?_
  intro i
  simp [e, tupleEnum, encode_hadamardCode_eq_dotProduct]

/-- **Weight Lemma**: The weight of the Hadamard encoding equals the total
number of tuples minus those with zero dot product. -/
lemma weight_encode_eq_total_minus_zero {x : Vec F n} (_hx : x ≠ 0) :
    weightVec (hadamardCode (F := F) (n := n) ⇀ₑ x) =
      Fintype.card (Fin n → F) -
        Fintype.card {y : Fin n → F | ∑ i : Fin n, y i * x i = 0} := by
  classical
  unfold weightVec hammingNorm
  have hcard : Fintype.card {i : Fin (Fintype.card (Fin n → F)) |
      (hadamardCode (F := F) (n := n) ⇀ₑ x) i ≠ 0} =
      (Finset.univ.filter (fun i : Fin (Fintype.card (Fin n → F)) =>
        (hadamardCode (F := F) (n := n) ⇀ₑ x) i ≠ 0)).card := by
    simp [Fintype.card_subtype]
  rw [← hcard]
  rw [Fintype.card_congr (nonzero_encode_indices_equiv_nonzero_dotProduct_tuples x)]
  exact Fintype.card_subtype_compl (fun y : Fin n → F => ∑ i : Fin n, y i * x i = 0)

/-- **Helper**: Find a position where `x` is nonzero. -/
lemma exists_nonzero_position {x : Vec F n} (hx : x ≠ 0) :
    ∃ j : Fin n, x j ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  ext i
  exact h i

/-- **Key Lemma**: Count of tuples with zero dot product.
    For nonzero `x`, exactly `|F|^(n-1)` tuples have zero dot product with `x`. -/
lemma count_zero_dot_product {x : Vec F n} (hx : x ≠ 0) :
    Fintype.card {y : Fin n → F | ∑ i : Fin n, y i * x i = 0} =
      Fintype.card F ^ (n - 1) := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    have h := _root_.zero_inner_product_card_gated (F := F) (n := n + 1) x hx (Nat.succ_pos n)
    simp only [innerProductGated, Nat.add_sub_cancel] at h
    exact h

/-- The zero dot product set is a subspace of dimension `n - 1`. -/
lemma zeroDotProductSet_card (x : Vec F n) (hx : x ≠ 0) :
    Fintype.card {y : Fin n → F | ∑ i : Fin n, y i * x i = 0} =
      Fintype.card F ^ (n - 1) := by
  exact count_zero_dot_product hx

/-- The total number of tuples is `|F|^n`. -/
lemma total_tuples_card : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
  simp [Fintype.card_fun]

/-- **Hadamard Distance Theorem**: The Hadamard code has distance
`|F|^n - |F|^(n-1)`. -/
theorem hadamard_distance (hn : 0 < n) :
    distance (hadamardCode (F := F) (n := n)) =
      Fintype.card F ^ n - Fintype.card F ^ (n - 1) := by
  have h_weight : ∀ x : Vec F n, x ≠ 0 →
      weightVec (hadamardCode (F := F) (n := n) ⇀ₑ x) =
        Fintype.card F ^ n - Fintype.card F ^ (n - 1) := by
    intro x hx
    rw [weight_encode_eq_total_minus_zero hx, total_tuples_card]
    rw [zeroDotProductSet_card x hx]
  have h_exists : ∃ x : Vec F n, x ≠ 0 := by
    refine ⟨fun i => if i = ⟨0, hn⟩ then (1 : F) else 0, ?_⟩
    intro h
    have h0 := congr_fun h ⟨0, hn⟩
    simp at h0
  have hcoe : ((Fintype.card F ^ n - Fintype.card F ^ (n - 1) : ℕ) : WithTop ℕ) =
      (Fintype.card F : WithTop ℕ) ^ n - (Fintype.card F : WithTop ℕ) ^ (n - 1) := by
    exact (WithTop.coe_sub (a := Fintype.card F ^ n)
      (b := Fintype.card F ^ (n - 1))).trans rfl
  unfold distance
  have h_set : {w : WithTop ℕ | ∃ x : Vec F n, x ≠ 0 ∧
      w = ↑(weightVec (hadamardCode (F := F) (n := n) ⇀ₑ x))} =
      {↑(Fintype.card F ^ n - Fintype.card F ^ (n - 1))} := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [h_weight x hx, hcoe]
    · intro hw
      rw [Set.mem_singleton_iff] at hw
      subst w
      obtain ⟨x, hx⟩ := h_exists
      exact ⟨x, hx, by simp [h_weight x hx, hcoe]⟩
  rw [h_set]
  simpa using hcoe

end HadamardDistance

end SuccinctProofs
