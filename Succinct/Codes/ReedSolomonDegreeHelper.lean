module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Card
public import Succinct.Codes.Hamming

public section

/-! ### Reed-Solomon Degree Helper

This file contains helper lemmas for polynomial root bounds
needed to complete the Reed-Solomon distance proof in `ReedSolomon.lean`.

The key issue is connecting the evaluation-based root counting with
degree-based arguments. We use Mathlib's polynomial root lemmas.

Paper reference: Section 1.3.2 - Reed-Solomon Distance
-/

noncomputable section

open scoped BigOperators

namespace SuccinctProofs

section ReedSolomonDegreeHelper

variable {F : Type*} [Field F] [DecidableEq F]

/-- The Hamming weight of the evaluation vector equals `m` minus the number of
roots among the evaluation points.

    For distinct points `α₁,...,αₘ` and polynomial `p`:
    `∥eval(p, α)∥₀ = m - |{i : p(αᵢ) = 0}|`.

    This gives an alternative formulation of the weight bound. -/
lemma eval_weight_eq_m_minus_roots {m : ℕ} {p : Polynomial F}
    {α : Fin m → F} (_h_distinct : Pairwise (fun i j => α i ≠ α j)) :
    ∥fun i : Fin m => p.eval (α i)∥₀ = m - Fintype.card {i : Fin m | p.eval (α i) = 0} := by
  unfold weightVec hammingNorm
  have hcard : Fintype.card {i : Fin m | p.eval (α i) = 0} =
      (Finset.univ.filter (fun i : Fin m => p.eval (α i) = 0)).card := by
    simp [Fintype.card_subtype]
  rw [hcard]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m => p.eval (α i) = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  simp only [ne_eq] at h ⊢
  omega

/-- For a non-zero polynomial of degree less than `n`, the evaluation vector
    at `m` distinct points has Hamming weight at least `m - n + 1`.

    This is the core bound for Reed-Solomon distance: if `p ≠ 0` has degree
    `< n`, then for distinct points `α₁,...,αₘ`, at most `n - 1` of the values
    `p(αᵢ)` can be zero.

    Equivalently: `|{i : p(αᵢ) = 0}| ≤ n - 1`, so `|{i : p(αᵢ) ≠ 0}| ≥ m - n + 1`. -/
lemma eval_poly_weight_of_degree_le {m n : ℕ} (p : Polynomial F)
    (hp : p ≠ 0) (hdeg : p.natDegree < n) (hle : n ≤ m)
    {α : Fin m → F} (h_distinct : Pairwise (fun i j => α i ≠ α j)) :
    weightVec (fun i : Fin m => p.eval (α i)) ≥ m - n + 1 := by
  -- Step 1: The weight equals m minus the number of roots among evaluation points
  rw [eval_weight_eq_m_minus_roots h_distinct]

  -- Step 2: The number of roots among distinct points is at most natDegree
  have h_roots_le_deg : Fintype.card {i : Fin m | p.eval (α i) = 0} ≤ p.natDegree := by
    have hcard : Fintype.card {i : Fin m | p.eval (α i) = 0} =
        (Finset.univ.filter (fun i : Fin m => p.eval (α i) = 0)).card := by
      simp [Fintype.card_subtype]
    rw [hcard]
    have h_map : Set.MapsTo α
        ↑(Finset.univ.filter (fun i : Fin m => p.eval (α i) = 0)) ↑(p.roots.toFinset) := by
      intro i hi
      rw [Finset.mem_coe] at hi
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (by simpa using hi))
    have h_inj : Set.InjOn α
        ↑(Finset.univ.filter (fun i : Fin m => p.eval (α i) = 0)) := by
      intro i _ j _ hij
      by_contra hne
      exact h_distinct hne hij
    exact (Finset.card_le_card_of_injOn α h_map h_inj).trans <| by
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)

  -- Step 3: Combine to get the bound
  have h3 : Fintype.card {i : Fin m | p.eval (α i) = 0} ≤ n - 1 := by
    exact h_roots_le_deg.trans (Nat.le_sub_one_of_lt hdeg)

  -- Step 4: m - roots ≥ m - (n - 1) = m - n + 1
  have h4 : m - Fintype.card {i : Fin m | p.eval (α i) = 0} ≥ m - (n - 1) := by
    exact Nat.sub_le_sub_left h3 m

  -- Step 5: Simplify m - (n - 1) to m - n + 1
  have h5 : m - (n - 1) = m - n + 1 := by
    omega

  omega

/-! ### Alternative Formulation Using Card Roots

This version directly uses Mathlib's root counting lemma,
which may be easier for Aristotle to prove.
-/

/-- A non-zero polynomial of degree at most `n - 1` has at most `n` distinct
roots in a finite field `F`.

    This is a direct application of Mathlib's root counting lemma. -/
lemma card_roots_le_natDegree [Fintype F] {p : Polynomial F} {n : ℕ}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ n - 1) :
    Fintype.card {β : F | p.eval β = 0} ≤ n := by
  have hcard : Fintype.card {β : F | p.eval β = 0} =
      (Finset.univ.filter (fun β : F => p.eval β = 0)).card := by
    simp [Fintype.card_subtype]
  rw [hcard]
  have h_card : (Finset.univ.filter (fun β : F => p.eval β = 0)).card ≤ p.natDegree := by
    have h_map : Set.MapsTo id
        ((Finset.univ.filter (fun β : F => p.eval β = 0) : Finset F) : Set F)
        ((p.roots.toFinset : Finset F) : Set F) := by
      intro β hβ
      rw [Finset.mem_coe] at hβ
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (by simpa using hβ))
    have h_inj : Set.InjOn id
        ((Finset.univ.filter (fun β : F => p.eval β = 0) : Finset F) : Set F) :=
      fun _ _ _ _ h => h
    exact (Finset.card_le_card_of_injOn id h_map h_inj).trans <| by
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

end ReedSolomonDegreeHelper

end SuccinctProofs
