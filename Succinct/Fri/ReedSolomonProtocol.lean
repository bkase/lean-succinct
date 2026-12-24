module
import Succinct.Codes.Lagrange

public import Succinct.Fri.FieldCode
public import Succinct.Fri.FRICompletenessDecomposition

public section

noncomputable section
open scoped BigOperators ENNReal

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {k s : ℕ}

/-- Reed-Solomon code at evaluation points `a` with dimension bound `s`, matching
`LinearCode.reedSolomon` (`Submodule.span` of the monomial columns `a i ^ j`). -/
@[expose]
def rsSpace (a : Vec F k) (s : ℕ) : Submodule F (Vec F k) :=
  Submodule.span F (Set.range fun (j : Fin s) (i : Fin k) => a i ^ j.val)

lemma mem_rsSpace_iff_eval (a : Vec F k) (s : ℕ) (v : Vec F k) :
    v ∈ rsSpace a s ↔ ∃ c : Fin s → F, v = reedSolomonEval a c := by
  simp only [rsSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext i; simp [reedSolomonEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext i; simp [reedSolomonEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩

lemma rsSpace_eq_degreeLT_map (a : Vec F k) (s : ℕ) :
    rsSpace a s = (Polynomial.degreeLT F s).map (LinearMap.pi fun i => Polynomial.leval (a i)) := by
  ext v
  rw [mem_rsSpace_iff_eval]
  simp only [Submodule.mem_map, Polynomial.mem_degreeLT]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨∑ j : Fin s, Polynomial.monomial j.val (c j), ?_, ?_⟩
    · by_cases hp : (∑ j : Fin s, Polynomial.monomial j.val (c j)) = 0
      · simp [hp]
      · refine (Polynomial.natDegree_lt_iff_degree_lt hp).mp ?_
        cases s with
        | zero => simp at hp
        | succ s =>
          have hle := Polynomial.natDegree_sum_le_of_forall_le Finset.univ
            (fun j : Fin (s + 1) => Polynomial.monomial j.val (c j)) fun j _ =>
              (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
          omega
    · ext i
      simp [reedSolomonEval, Polynomial.eval_finsetSum]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun j => p.coeff j.val, ?_⟩
    ext i
    by_cases hp0 : p = 0
    · simp [hp0, reedSolomonEval]
    · have hdeg : p.natDegree < s := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
      change p.eval (a i) = ∑ j : Fin s, p.coeff j.val * a i ^ j.val
      rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]

/-- Even coefficients of an even-length coefficient vector. -/
@[expose]
def rsEven (c : Fin (2 * s) → F) : Fin s → F :=
  fun j => c ⟨2 * j.val, by omega⟩

/-- Odd coefficients of an even-length coefficient vector. -/
@[expose]
def rsOdd (c : Fin (2 * s) → F) : Fin s → F :=
  fun j => c ⟨2 * j.val + 1, by omega⟩

lemma rs_split_eval (c : Fin (2 * s) → F) (x : F) :
    (∑ j, c j * x ^ j.val) =
      (∑ j, rsEven c j * (x ^ 2) ^ j.val) + x * (∑ j, rsOdd c j * (x ^ 2) ^ j.val) := by
  have h := eval_split_even_odd_core c x
  have he : (∑ j : Fin ((2 * s + 1) / 2), coeffsEven c j * (x ^ 2) ^ j.val) =
      ∑ j : Fin s, rsEven c j * (x ^ 2) ^ j.val := by
    refine Fintype.sum_equiv (finCongr (by omega : (2 * s + 1) / 2 = s)) _ _ ?_
    intro j
    rfl
  have ho : (∑ j : Fin ((2 * s) / 2), coeffsOdd c j * (x ^ 2) ^ j.val) =
      ∑ j : Fin s, rsOdd c j * (x ^ 2) ^ j.val := by
    refine Fintype.sum_equiv (finCongr (by omega : (2 * s) / 2 = s)) _ _ ?_
    intro j
    rfl
  rwa [he, ho] at h

/-- The polynomial even/odd decomposition on a paired domain `(a, -a)`. -/
theorem rs_halving_decomposition (a : Vec F k) (c : Fin (2 * s) → F) :
    reedSolomonEval (Fin.append a (-a)) c =
      Fin.append
        (fun i => reedSolomonEval (fun j => a j ^ 2) (rsEven c) i +
          a i * reedSolomonEval (fun j => a j ^ 2) (rsOdd c) i)
        (fun i => reedSolomonEval (fun j => a j ^ 2) (rsEven c) i -
          a i * reedSolomonEval (fun j => a j ^ 2) (rsOdd c) i) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [reedSolomonEval, Fin.append_left] using rs_split_eval c (a j)
  · simpa only [reedSolomonEval, Fin.append_right, Pi.neg_apply, neg_sq, neg_mul,
      sub_eq_add_neg] using rs_split_eval c (-a j)

lemma rs_join_mem (a : Vec F k) (x y : Vec F k)
    (hx : x ∈ rsSpace (fun i => a i ^ 2) s) (hy : y ∈ rsSpace (fun i => a i ^ 2) s) :
    Fin.append (fun i => x i + a i * y i) (fun i => x i - a i * y i) ∈
      rsSpace (Fin.append a (-a)) (2 * s) := by
  obtain ⟨c, rfl⟩ := (mem_rsSpace_iff_eval _ _ _).mp hx
  obtain ⟨d, rfl⟩ := (mem_rsSpace_iff_eval _ _ _).mp hy
  let b : Fin (2 * s) → F := fun i =>
    if i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else d ⟨i.val / 2, by omega⟩
  have he : rsEven b = c := by ext i; simp [rsEven, b]
  have ho : rsOdd b = d := by
    ext i
    simp only [rsOdd, b]
    rw [ite_eq_right (by omega : (2 * i.val + 1) % 2 ≠ 0)]
    congr 1
    apply Fin.ext
    dsimp
    omega
  rw [mem_rsSpace_iff_eval]
  refine ⟨b, ?_⟩
  rw [rs_halving_decomposition, he, ho]

theorem rs_halving_basis_aligned (a : Vec F k) (q : ℕ) :
    BasisAligned (halvingT₀ k) (halvingT₁ a)
      (rsSpace (Fin.append a (-a)) (2 * s)) (rsSpace (fun i => a i ^ 2) s) q (2 * q) :=
  halving_basis_aligned a _ _ q (fun x hx y hy => rs_join_mem a x y hx hy)

theorem rs_halving_splits (a : Vec F k) (v : Vec F (k + k))
    (hv : v ∈ rsSpace (Fin.append a (-a)) (2 * s)) :
    ∃ X : Mat F k 2, (∀ j, col X j ∈ rsSpace (fun i => a i ^ 2) s) ∧
      reconstruct (halvingT₀ k) (halvingT₁ a) X = v := by
  obtain ⟨c, rfl⟩ := (mem_rsSpace_iff_eval _ _ _).mp hv
  let x := reedSolomonEval (fun i => a i ^ 2) (rsEven c)
  let y := reedSolomonEval (fun i => a i ^ 2) (rsOdd c)
  refine ⟨fun i j => ![x i, y i] j, ?_, ?_⟩
  · intro j
    rw [mem_rsSpace_iff_eval]
    fin_cases j
    · exact ⟨rsEven c, rfl⟩
    · exact ⟨rsOdd c, rfl⟩
  · have h := reconstruct_halving a (show Mat F k 2 from fun i j => ![x i, y i] j)
    exact h.trans (rs_halving_decomposition a c).symm

/-- The Reed-Solomon subspace has distance at least `k - s + 1` at distinct points.
Mathlib's polynomial uniqueness theorem bounds the number of zero evaluations. -/
theorem rsSpace_distance (a : Vec F k) (ha : Function.Injective a)
    (hs : 0 < s) (hle : s ≤ k) :
    ((k - s + 1 : ℕ) : ℕ∞) ≤ subspaceDistance (rsSpace a s) := by
  classical
  rw [le_subspaceDistance_iff]
  intro v hv hv0
  obtain ⟨c, rfl⟩ := (mem_rsSpace_iff_eval _ _ _).mp hv
  let Z := {i : Fin k // reedSolomonEval a c i = 0}
  have hc : hammingNorm (reedSolomonEval a c) = k - Fintype.card Z := by
    simpa only [hammingNorm, Z, Fintype.card_fin, Fintype.card_subtype,
      Set.mem_ofPred_eq] using
      Fintype.card_subtype_compl (fun i : Fin k => reedSolomonEval a c i = 0)
  have hz : Fintype.card Z < s := by
    by_contra h
    have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (polyOfVec c)
      (f := fun i : Z => a i.val)
      (ha.comp Subtype.val_injective) (fun i : Z => by
        simpa [polyOfVec_eval, evalPolyOfVec, reedSolomonEval, Function.comp_apply] using i.property)
      ((polyOfVec_natDegree_lt c hs).trans_le (by omega : s ≤ Fintype.card Z))
    apply hv0
    ext i
    simpa [polyOfVec_eval, evalPolyOfVec, reedSolomonEval] using
      congrArg (fun p : Polynomial F => p.eval (a i)) hp
  exact_mod_cast (show k - s + 1 ≤ hammingNorm (reedSolomonEval a c) by rw [hc]; omega)

/-- The recursive prover's even/odd columns give the existing `friFold` operation.
The domain is written with adjacent pairs here, rather than the block order used by `rsSpace`. -/
theorem rs_honest_fold_eq (points : Vec F (2 * k)) (a : Vec F k)
    (c : Fin (2 * s) → F) (alpha : F) (hk : 0 < k)
    (hpos : ∀ j : Fin k, points ⟨2 * j.val, by omega⟩ = a j)
    (hneg : ∀ j : Fin k, points ⟨2 * j.val + 1, by omega⟩ = -a j)
    (ha : ∀ j, a j ≠ 0) (h2 : (2 : F) ≠ 0) :
    (fun j : Fin k => friFold (reedSolomonEval points c) alpha points (by omega)
      ⟨j.val, by omega⟩) =
      reedSolomonEval (fun i => a i ^ 2) (fun i => rsEven c i + alpha * rsOdd c i) := by
  ext j
  let E := reedSolomonEval (fun i => a i ^ 2) (rsEven c) j
  let O := reedSolomonEval (fun i => a i ^ 2) (rsOdd c) j
  have hp : reedSolomonEval points c ⟨2 * j.val, by omega⟩ = E + a j * O := by
    simpa [reedSolomonEval, hpos j, E, O] using rs_split_eval c (a j)
  have hn : reedSolomonEval points c ⟨2 * j.val + 1, by omega⟩ = E - a j * O := by
    simpa [reedSolomonEval, hneg j, E, O, neg_sq, sub_eq_add_neg] using rs_split_eval c (-a j)
  have heval : reedSolomonEval (fun i => a i ^ 2)
      (fun i => rsEven c i + alpha * rsOdd c i) j = E + alpha * O := by
    simp [reedSolomonEval, E, O, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [heval]
  change (reedSolomonEval points c ⟨2 * j.val, by omega⟩ +
    reedSolomonEval points c ⟨2 * j.val + 1, by omega⟩) / 2 + alpha *
    (reedSolomonEval points c ⟨2 * j.val, by omega⟩ -
      reedSolomonEval points c ⟨2 * j.val + 1, by omega⟩) /
      (2 * points ⟨2 * j.val, by omega⟩) = E + alpha * O
  rw [hp, hn, hpos]
  exact friFold_algebraic_identity E O (a j) alpha (ha j) h2

/-- The usual FRI fold lies in precisely the RS subspace used by the recursive model. -/
theorem rs_honest_fold_mem (points : Vec F (2 * k)) (a : Vec F k)
    (c : Fin (2 * s) → F) (alpha : F) (hk : 0 < k)
    (hpos : ∀ j : Fin k, points ⟨2 * j.val, by omega⟩ = a j)
    (hneg : ∀ j : Fin k, points ⟨2 * j.val + 1, by omega⟩ = -a j)
    (ha : ∀ j, a j ≠ 0) (h2 : (2 : F) ≠ 0) :
    (fun j : Fin k => friFold (reedSolomonEval points c) alpha points (by omega)
      ⟨j.val, by omega⟩) ∈ rsSpace (fun i => a i ^ 2) s :=
  (mem_rsSpace_iff_eval _ _ _).mpr
    ⟨fun i => rsEven c i + alpha * rsOdd c i,
      rs_honest_fold_eq points a c alpha hk hpos hneg ha h2⟩

/-- A repeated-squaring Reed-Solomon chain with the distance and threshold conditions
needed at each reduction. The parent domain is `(a, -a)` and the child domain is `a²`. -/
inductive RSFriSystem (F : Type*) [Field F] [DecidableEq F] :
    {k s : ℕ} → Vec F k → ℕ → Type _ where
  | terminal {k : ℕ} (a : Vec F k) (s q : ℕ) : RSFriSystem F (s := s) a q
  | step {k s : ℕ} (a : Vec F k) (q₀ q t : ℕ)
      (next : RSFriSystem F (s := s) (fun i => a i ^ 2) q) :
      RSFriSystem F (s := 2 * s) (Fin.append a (-a)) q₀

namespace RSFriSystem

variable {a : Vec F k} {q₀ : ℕ}

/-- Numeric distance conditions on each squared domain and tolerance. -/
@[expose]
def Valid : {k s : ℕ} → {a : Vec F k} → {q : ℕ} → RSFriSystem F (s := s) a q → Prop
  | _, _, _, _, .terminal .. => True
  | _, _, _, _, @RSFriSystem.step _ _ _ k s a q₀ q _ next =>
      0 < s ∧ s ≤ k ∧ Function.Injective (fun i => a i ^ 2) ∧
        4 * q < k - s + 1 ∧ 3 * q ≤ q₀ ∧ Valid next

/-- Instantiate generalized FRI with Reed-Solomon subspaces and the halving blocks. -/
@[expose]
def toFriSystem : {k s : ℕ} → {a : Vec F k} → {q : ℕ} →
    RSFriSystem F (s := s) a q → FriSystem F k (rsSpace a s) q
  | k, s, a, q, .terminal .. => .terminal k (rsSpace a s) q
  | _, _, _, _, .step a q₀ q t next =>
      .step _ _ q₀ q t (halvingT₀ _) (halvingT₁ a) (toFriSystem next)

/-- The concrete RS distance and halving lemmas discharge generalized FRI's hypotheses. -/
theorem valid (P : RSFriSystem F (s := s) a q₀) (hvalid : Valid P) :
    FriSystem.Valid P.toFriSystem := by
  induction P with
  | terminal => trivial
  | step a q₀ q t next ih =>
    obtain ⟨hs, hle, ha, hq, hthreshold, hnext⟩ := hvalid
    exact ⟨by omega,
      (WithTop.coe_lt_coe.mpr hq).trans_le (rsSpace_distance _ ha hs hle),
      rs_halving_basis_aligned a q, hthreshold, ih hnext⟩

theorem splits (P : RSFriSystem F (s := s) a q₀) : FriSystem.Splits P.toFriSystem := by
  induction P with
  | terminal => trivial
  | step a q₀ q t next ih =>
    exact ⟨fun y hy => rs_halving_splits a y hy, ih⟩

/-- Completeness for the full recursive Reed-Solomon protocol, for every challenge transcript. -/
theorem fri_rs_completeness {m : ℕ} (G : Mat F m 2)
    (P : RSFriSystem F (s := s) a q₀) (y : Vec F k) (hy : y ∈ rsSpace a s) :
    ∃ strategy : FriSystem.Strategy m P.toFriSystem,
      ∀ ω, FriSystem.Accept G P.toFriSystem strategy y ω :=
  FriSystem.completeness G P.toFriSystem P.splits y hy

/-- Soundness for the same recursive RS protocol, with the concrete error `1 / |F|`. -/
theorem fri_rs_soundness [Fintype F] (P : RSFriSystem F (s := s) a q₀) (hvalid : Valid P)
    (strategy : FriSystem.Strategy (Fintype.card F) P.toFriSystem) (y : Vec F k) :
    Succinct.Prob.ProbImpEv (FriSystem.randomness (Fintype.card F) P.toFriSystem)
      {ω | FriSystem.Accept (friFieldGenerator F) P.toFriSystem strategy y ω}
      {_ω | vectorClose y (rsSpace a s) q₀}
      ((FriSystem.parameters P.toFriSystem).map (fun b =>
        ((b.2.1 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F +
          (1 - ((b.2.1 + 1 : ℕ) : ℝ≥0∞) / b.1) ^ b.2.2)).sum := by
  have h := FriSystem.generalized_fri_soundness (friFieldGenerator F) (Fintype.card F - 1)
    (friFieldGenerator_distance F) Fintype.card_pos (Nat.sub_le _ _) P.toFriSystem (P.valid hvalid) strategy y
  simpa only [FriSystem.error_eq_parameter_sum, friFieldGenerator_error, mul_one_div] using h

end RSFriSystem

end SuccinctProofs
