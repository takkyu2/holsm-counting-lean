module

public import Holsm.Housing
public import Holsm.Exhaustion

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (r : Representation σ F)
variable [Nonempty σ]

lemma physical_tile (a : Regular A p J) (b : Room A p' J)
    (c : Controls A J M) (hl : 64*J ≤ side p.G/J)
    {e : p.G ↪ p'.G} (h : e.trans (cell p' 0) = cell p t) :
    (block r b).Tile a.room.box M (onSites σ e) := by
  obtain ⟨Z,he,hc⟩ := outside_split r _ _ _ h A
  let m := Fintype.card (Seam A p t J)
  let v := (Fintype.equivFin (Seam A p t J)).symm
  have hg (X : Op (Spins σ p.G)) :
      (block r b).π (onSites σ e X) = r.π (cell p t) X := by
    change r.π (cell p' 0) _ = _
    rw [r.nest,h]
  have hp := c.pos
  have hj := a.size.pos
  refine ⟨Z + (a.room.bottom:ℂ) • 1,m,r.seam a.room t ∘ v,?_,?_,?_,?_,?_⟩
  · rw [block_H,hg,he,r.local_decomposition a.room,← a.room.raw,map_add,map_smul,map_one,
      show ∑ k : Fin m, (r.seam a.room t ∘ v) k = _ from v.sum_comp (r.seam a.room t)]
    abel
  · intro X
    rw [hg]
    exact (hc _).add_left ((Commute.one_left _).smul_left _)
  · refine (v.sum_comp (fun k => ‖r.seam a.room t k‖)).le.trans ?_
    exact (r.seam_total a t).trans (mul_le_mul_of_nonneg_right c.surface (side_pos _).le)
  · intro k
    let x := address (v k)
    refine ⟨patch p.d x (2*J),(a.room.grid.upper _ _ (by positivity)).trans c.overlap,?_⟩
    intro j hj
    rw [hg]
    exact r.seam_shift a.room _ (lt_of_not_ge fun hu => hj (patch_iff.mpr hu))
  · intro k j hj'
    have hh : sep p.d 0 j ≤ 3*(side p.G/M) := patch_iff.mp hj'
    have ht := a.far hl (v k) (y:=j) (by linarith [c.radius p])
    rw [hg,hg]
    exact ⟨r.seam_shift a.room _ ht,r.seam_density a.room _ ht⟩

/-- Compatibility with all sufficiently large target periods is a theorem
about the placement of this one microscopic interaction. -/
lemma fits_all (e : Exhaustion A J M) (a : Regular A p J) (hl : 64*J ≤ side p.G/J) :
    ∀ᶠ n in atTop, ∃ f : p.G → (e.P n).G, Chart p.d (e.P n).d f (side p.G/M) ∧
      ∀ x ∈ core (e.P n) J, ∃ φ : Op (Spins σ p.G) →⋆ₐ[ℂ] Op (Spins σ (e.P n).G),
        (block r (e.regular n).room).Tile a.room.box M φ ∧
        ∀ j ∈ patch p.d 0 (2*(side p.G/M)), φ (density A p j) = density A (e.P n) (x+f j) := by
  filter_upwards [e.grow.eventually (eventually_ge_atTop (800*J*side p.G)),
    e.grow.eventually (eventually_ge_atTop (side p.G/J))] with n hh hs
  refine ⟨_,chart_room a (e.regular n) e.ctl hs,?_⟩
  intro x hx
  obtain ⟨f,hf,he⟩ := housing a (e.regular n) hh hx
  exact ⟨onSites σ f,physical_tile r a (e.regular n).room e.ctl hl he,fun _ hj =>
    weave_housed a e.ctl hf hj⟩

end Spin

end Holsm
