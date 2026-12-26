module

public import Holsm.ChargeImage

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

lemma image_equiv (e : G ≃+ H) (N : ℤ) :
    Nat.card (imageN G N) = Nat.card (imageN H N) := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro x
  change x ∈ imageN G N ↔ e x ∈ imageN H N
  rw [mem_imageN,mem_imageN]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e p,(map_zsmul e N p).symm⟩
  · rintro ⟨p,hp⟩
    exact ⟨e.symm p,e.injective (by rw [map_zsmul,e.apply_symm_apply,hp])⟩

lemma image_prod (G H : Type) [AddCommGroup G] [AddCommGroup H] (N : ℤ) :
    Nat.card (imageN (G × H) N) = Nat.card (imageN G N) * Nat.card (imageN H N) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr {
    toFun x := (⟨x.val.1,?_⟩,⟨x.val.2,?_⟩)
    invFun y := ⟨(y.1.val,y.2.val),?_⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  · obtain ⟨p,hp⟩ := mem_imageN.mp x.property
    exact mem_imageN.mpr ⟨p.1,congrArg Prod.fst hp⟩
  · obtain ⟨p,hp⟩ := mem_imageN.mp x.property
    exact mem_imageN.mpr ⟨p.2,congrArg Prod.snd hp⟩
  · obtain ⟨x,hx⟩ := mem_imageN.mp y.1.property
    obtain ⟨z,hz⟩ := mem_imageN.mp y.2.property
    exact mem_imageN.mpr ⟨(x,z),Prod.ext hx hz⟩

variable [Fintype G]

/-- Restrict a preimage character to the image of multiplication by N.
Injectivity needs no classification of the finite group. -/
lemma orbit_upper (G : Type) [AddCommGroup G] [Fintype G] (N : ℤ) :
    orbitSize G N ≤ Nat.card (imageN G N) := by
  classical
  let S := imageN (AddChar G ℂ) N
  choose p hp using (fun x : S => mem_imageN.mp x.property)
  let f := fun x : S => (p x).compAddMonoidHom (imageN G N).subtype
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← hp,← hp]
    ext z
    have ht : p x (N • z) = p y (N • z) :=
      DFunLike.congr_fun h (⟨N • z,mem_imageN.mpr ⟨z,rfl⟩⟩ : imageN G N)
    simpa only [AddChar.zsmul_apply,AddChar.map_zsmul_eq_zpow] using ht
  have hh := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_eq_fintype_card (α:=AddChar (imageN G N) ℂ),AddChar.card_eq,
    ← Nat.card_eq_fintype_card] at hh

lemma orbit_primal (G : Type) [AddCommGroup G] [Fintype G] (N : ℤ) :
    orbitSize G N = Nat.card (imageN G N) := by
  refine le_antisymm (orbit_upper G N) ?_
  rw [image_equiv AddChar.doubleDualEquiv N]
  exact orbit_upper (AddChar G ℂ) N

lemma orbit_cyclic (G : Type) [AddCommGroup G] [Fintype G] [IsAddCyclic G] (N : ℤ) :
    orbitSize G N = Fintype.card G / (Fintype.card G).gcd N.natAbs := by
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_generator (α:=G)
  have he : imageN G N = AddSubgroup.zmultiples (N • x) := by
    ext z
    rw [mem_imageN,AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hx y)
      exact ⟨k,smul_comm ..⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k • x,smul_comm ..⟩
  have ho : addOrderOf x = Fintype.card G := by
    have ht : AddSubgroup.zmultiples x = ⊤ := eq_top_iff.mpr fun z _ => hx z
    rw [← Nat.card_zmultiples,ht,← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.Set.univ G)
  rw [orbit_primal,he,Nat.card_zmultiples,addOrderOf_zsmul,ho]

/-- The Smith factor formula for orbitSize, also valid when s or t is 1.
Only the displayed decomposition matters, not the choice of basis. -/
theorem orbit_smith {s t : ℕ} [NeZero s] [NeZero t]
    (e : G ≃+ ZMod s × ZMod t) (N : ℤ) :
    orbitSize G N = (s / s.gcd N.natAbs) * (t / t.gcd N.natAbs) := by
  rw [orbit_primal,image_equiv e N,image_prod,← orbit_primal,← orbit_primal,
    orbit_cyclic,orbit_cyclic,ZMod.card,ZMod.card]

end Holsm
