module

public import Holsm.Smith

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G] {q : Site →+ G}

/-- The two Smith coordinates can be different types. -/
def twoFactors (r : Fin 2 → ℕ) : (∀ i, ZMod (r i)) ≃+ ZMod (r 0) × ZMod (r 1) where
  toFun x := (x 0,x 1)
  invFun x := Fin.cons (α:=fun i : Fin 2 => ZMod (r i)) x.1
    (Fin.cons (α:=fun i : Fin 1 => ZMod (r i.succ)) x.2 (fun i : Fin 0 => Fin.elim0 i))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl
  map_add' _ _ := rfl

/-- Obtain the factors from the actual period kernel. No rectangular
presentation or coordinates on the dual group are required. -/
theorem quotient_factors (hq : Function.Surjective q) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Nonempty (G ≃+ ZMod s × ZMod t) ∧
      Fintype.card G = s*t ∧
      ∀ N : ℤ, orbitSize G N = (s / s.gcd N.natAbs) * (t / t.gcd N.natAbs) := by
  let K := q.toIntLinearMap.ker
  let e : (Site ⧸ K) ≃+ G := (q.toIntLinearMap.quotKerEquivOfSurjective hq).toAddEquiv
  have hf := K.finiteQuotient_iff.mp (Finite.of_equiv G e.symm.toEquiv)
  let b := Module.Basis.finTwoProd ℤ
  let r := fun i => (Submodule.smithNormalFormCoeffs b hf i).natAbs
  have hr : ∀ i, NeZero (r i) := fun i =>
    ⟨Int.natAbs_ne_zero.mpr (Submodule.smithNormalFormCoeffs_ne_zero b hf i)⟩
  let f := (e.symm.trans (K.quotientEquivPiZMod b hf)).trans (twoFactors r)
  refine ⟨r 0,r 1,Nat.pos_of_ne_zero (hr 0).out,Nat.pos_of_ne_zero (hr 1).out,
    ⟨f⟩,?_,orbit_smith f⟩
  rw [Fintype.card_congr f.toEquiv,Fintype.card_prod,ZMod.card,ZMod.card]

omit [Fintype G] in
lemma cyclic_of_tilt (hq : Function.Surjective q) {l : ℤ} (hp : q (l,1) = 0) :
    IsAddCyclic G := by
  refine ⟨q (1,0),?_⟩
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := hq x
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨i-j*l,?_⟩
  have he : (i,j) = (i-j*l) • ((1,0):Site) + j • ((l,1):Site) := by
    ext <;> simp
  nth_rw 1 [he]
  rw [map_add,map_zsmul,map_zsmul,hp,smul_zero,add_zero]

theorem tilted_orbit (hq : Function.Surjective q) {l : ℤ} (hp : q (l,1) = 0) (N : ℤ) :
    orbitSize G N = Fintype.card G / (Fintype.card G).gcd N.natAbs := by
  let : IsAddCyclic G := cyclic_of_tilt hq hp
  exact orbit_cyclic G N

end Holsm
