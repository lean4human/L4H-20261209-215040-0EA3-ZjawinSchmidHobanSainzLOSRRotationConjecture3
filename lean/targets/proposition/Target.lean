import Mathlib

open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder

abbrev ZjawinSchmidHobanSainz.MatrixMap (A B R : Type*) [Semiring R] :=
  Matrix A A R →ₗ[R] Matrix B B R

/-- Tensor product of matrix maps, in the standard product basis.

The basis construction follows Physlib's MatrixMap.kron (Apache-2.0,
6a09b2d1761a0d4430083045a247eb121d8da260), as adapted in the pinned
TrureTuring FiniteKrausChannel module. -/
noncomputable def ZjawinSchmidHobanSainz.kron
    {A B C D R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    [Fintype D] [DecidableEq C] [CommSemiring R]
    (M₁ : ZjawinSchmidHobanSainz.MatrixMap A B R)
    (M₂ : ZjawinSchmidHobanSainz.MatrixMap C D R) :
    ZjawinSchmidHobanSainz.MatrixMap (A × C) (B × D) R :=
  let h₁ := LinearMap.toMatrix
    (Module.Basis.tensorProduct (Matrix.stdBasis R A A) (Matrix.stdBasis R C C))
    (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D))
    (TensorProduct.map M₁ M₂)
  let r₁ := Equiv.prodProdProdComm B B D D
  let r₂ := Equiv.prodProdProdComm A A C C
  let h₂ := Matrix.reindex r₁ r₂ h₁
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C)) (Matrix.stdBasis R (B × D) (B × D)) h₂

def ZjawinSchmidHobanSainz.IsPositive
    {A B R : Type*} [Fintype A] [Fintype B] [RCLike R]
    (M : ZjawinSchmidHobanSainz.MatrixMap A B R) : Prop :=
  ∀ ⦃x⦄, x.PosSemidef → (M x).PosSemidef

def ZjawinSchmidHobanSainz.IsCompletelyPositive
    {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [RCLike R]
    (M : ZjawinSchmidHobanSainz.MatrixMap A B R) : Prop :=
  ∀ n : ℕ, ZjawinSchmidHobanSainz.IsPositive
    (ZjawinSchmidHobanSainz.kron M
      (LinearMap.id : ZjawinSchmidHobanSainz.MatrixMap (Fin n) (Fin n) R))

abbrev ZjawinSchmidHobanSainz.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def ZjawinSchmidHobanSainz.qubitX : ZjawinSchmidHobanSainz.QubitMatrix := !![0, 1; 1, 0]

def ZjawinSchmidHobanSainz.qubitZ : ZjawinSchmidHobanSainz.QubitMatrix := !![1, 0; 0, -1]

def ZjawinSchmidHobanSainz.bellCoefficients : ZjawinSchmidHobanSainz.QubitMatrix :=
  !![1, 0; 0, 1]

noncomputable def ZjawinSchmidHobanSainz.bellVector : Fin 2 × Fin 2 → ℂ :=
  fun ij => ZjawinSchmidHobanSainz.bellCoefficients ij.1 ij.2 / (Real.sqrt 2 : ℂ)

noncomputable def ZjawinSchmidHobanSainz.bellDensity :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec ZjawinSchmidHobanSainz.bellVector (star ZjawinSchmidHobanSainz.bellVector)

noncomputable def ZjawinSchmidHobanSainz.chshAlice (x a : Fin 2) :
    ZjawinSchmidHobanSainz.QubitMatrix :=
  (1 / 2 : ℂ) • (1 + (if a = 0 then 1 else -1 : ℂ) •
    (if x = 0 then ZjawinSchmidHobanSainz.qubitZ else ZjawinSchmidHobanSainz.qubitX))

noncomputable def ZjawinSchmidHobanSainz.controlled
    (Q P : ZjawinSchmidHobanSainz.QubitMatrix) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Matrix.blockDiagonal ![Q, P]).submatrix Prod.swap Prod.swap

noncomputable def ZjawinSchmidHobanSainz.partialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d => ∑ a, joint (a, b) (a, d)

noncomputable def ZjawinSchmidHobanSainz.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

open ZjawinSchmidHobanSainz

private theorem zshs_partialTraceLeft_add {A B : Type*} [Fintype A]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (X + Y) = partialTraceLeft X + partialTraceLeft Y := by
  ext i j
  simp [partialTraceLeft, Finset.sum_add_distrib]

private theorem zshs_partialTraceRight_add {A B : Type*} [Fintype B]
    (X Y : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (X + Y) = partialTraceRight X + partialTraceRight Y := by
  ext i j
  simp [partialTraceRight, Finset.sum_add_distrib]

private theorem zshs_partialTraceRight_smul
    {S A B : Type*} [DistribSMul S ℂ] [Fintype B]
    (c : S) (X : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (c • X) = c • partialTraceRight X := by
  ext i j
  simp [partialTraceRight, Finset.smul_sum]

/-- Complete positivity at all finite amplifications, and trace preservation on all matrices. -/
def ZjawinSchmidHobanSainz.IsCPTP {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (φ : MatrixMap A B ℂ) : Prop :=
  ZjawinSchmidHobanSainz.IsCompletelyPositive φ ∧ ∀ X, (φ X).trace = X.trace

abbrev ZjawinSchmidHobanSainz.Assemblage := Fin 2 → Fin 2 → MatrixMap (Fin 2) (Fin 2) ℂ

/-- Rotation around the y axis, with the source's half-angle convention. -/
noncomputable def ZjawinSchmidHobanSainz.rotationY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.planeConformalMatrix (Real.cos (θ / 2) : ℂ) (Real.sin (θ / 2) : ℂ)
    (by exact_mod_cast (Real.cos_sq_add_sin_sq (θ / 2)).trans_ne one_ne_zero)).val

/-- Section 2.3.1, family (11): Bell input, controlled rotation, trace B, then measurement and trace A. -/
noncomputable def ZjawinSchmidHobanSainz.assemblage (θ : ℝ) : Assemblage := fun a x =>
  { toFun := fun ρ =>
      let gate := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ controlled 1 (rotationY θ)
      let joint := Matrix.reindex (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)) (bellDensity ⊗ₖ ρ)
      let evolved := gate * joint * gate.conjTranspose
      let reduced := partialTraceRight (evolved.submatrix
        (fun p : (Fin 2 × Fin 2) × Fin 2 => (p.1.1, (p.2, p.1.2)))
        (fun p : (Fin 2 × Fin 2) × Fin 2 => (p.1.1, (p.2, p.1.2))))
      partialTraceLeft ((chshAlice x a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * reduced)
    map_add' := by
      intro ρ σ
      dsimp only
      simp only [Matrix.kronecker_add, Matrix.reindex_apply, Matrix.submatrix_add,
        Pi.add_apply, Matrix.mul_add, Matrix.add_mul, zshs_partialTraceRight_add,
        zshs_partialTraceLeft_add]
    map_smul' := by
      intro z ρ
      dsimp only
      simp only [RingHom.id_apply, Matrix.kronecker_smul, Matrix.reindex_apply,
        Matrix.submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
        zshs_partialTraceRight_smul]
      ext i j
      unfold partialTraceLeft
      exact (Finset.mul_sum _ _ _).symm }

/-- Section 2.2, Equation (5), including shared randomness, no retrocausation and memory. -/
def ZjawinSchmidHobanSainz.LOSRConvertible (I I' : Assemblage) : Prop :=
  ∃ (Λ S : Type) (fΛ : Fintype Λ) (fS : Fintype S) (dS : DecidableEq S),
    letI := fΛ
    letI := fS
    letI := dS
    ∃ (p : Λ → ℝ) (q : Λ → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (pre : Λ → MatrixMap (Fin 2) (Fin 2 × S) ℂ)
      (post : Λ → MatrixMap (Fin 2 × S) (Fin 2) ℂ),
      (∀ l, 0 ≤ p l) ∧ (∑ l, p l) = 1 ∧
      (∀ l a' x a x', 0 ≤ q l a' x a x') ∧
      (∀ l a x', ∑ a', ∑ x, q l a' x a x' = 1) ∧
      (∀ l x x' a₁ a₂, ∑ a', q l a' x a₁ x' = ∑ a', q l a' x a₂ x') ∧
      (∀ l, IsCPTP (pre l)) ∧ (∀ l, IsCPTP (post l)) ∧
      ∀ a' x' ρ, I' a' x' ρ = ∑ l, ∑ a, ∑ x,
        (p l * q l a' x a x') •
          post l (ZjawinSchmidHobanSainz.kron (I a x) (LinearMap.id : MatrixMap S S ℂ) (pre l ρ))

/-- Zjawin–Schmid–Hoban–Sainz Conjecture 3, for the literal family and LOSR formula. -/
def wishpool_target_prop : Prop :=
  ∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioc 0 (Real.pi / 2) → θ₂ ∈ Set.Ioc 0 (Real.pi / 2) →
    (LOSRConvertible (assemblage θ₁) (assemblage θ₂) ↔ θ₁ ≥ θ₂)
