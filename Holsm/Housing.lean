module

public import Holsm.Sample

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

/-- Place a complete small fundamental domain around a sampled site. -/
lemma housing (a : Regular A p J) (b : Regular A p' J)
    (h : 800*J*side p.G ≤ side p'.G/J) {i : p'.G} (hi : i ∈ core p' J) :
    ∃ e : p.G ↪ p'.G, (∀ j, e j = i+p'.q (p.cut j)) ∧
      e.trans (cell p' 0) = cell p (p'.cut i) := by
  have hi' : ‖xy (p'.line i)‖ ≤ side p'.G/J/100 := p'.shortest.ball.mp hi
  have hl := div_pos (side_pos p'.G) b.size.pos
  have he : p'.cut i = p'.line i := by
    have ht := p'.nearest.unique b.space (u:=p'.line i) (by linarith)
    rwa [p'.shortest.section'] at ht
  let e := fun j => i+p'.q (p.cut j)
  have hn (j : p.G) : cell p' 0 (e j) = cell p (p'.cut i) j := by
    have hh : 3*‖xy (p'.cut i+p.cut j)‖ < side p'.G/J := by
      rw [he,xy_add]
      linarith [norm_add_le (xy (p'.line i)) (xy (p.cut j)),a.shape.length p.nearest j]
    have hu := p'.nearest.unique b.space hh
    rw [map_add,p'.nearest.section'] at hu
    rw [cell_apply,zero_add,cell_apply]
    exact hu
  have ht : Function.Injective e := fun j k h' =>
    (cell p (p'.cut i)).injective (by rw [← hn j,← hn k,h'])
  exact ⟨⟨e,ht⟩,fun _ => rfl,Function.Embedding.ext hn⟩

lemma chart_room (a : Regular A p J) (b : Regular A p' J) (c : Controls A J M)
    (hl : side p.G/J ≤ side p'.G/J) :
    Chart p.d p'.d (p'.q ∘ p.line) (side p.G/M) := by
  have ht : 8*(side p.G/M)+1 ≤ side p.G/J := by
    linarith [a.large,a.size.one,c.radius p]
  exact p.shortest.chart p'.shortest (div_pos (side_pos _) c.pos).le
    (a.space.mono ht) (b.space.mono (ht.trans hl))

lemma weave_housed (a : Regular A p J) (c : Controls A J M)
    {e : p.G ↪ p'.G} {i : p'.G} (h : ∀ j, e j = i+p'.q (p.cut j))
    {j : p.G} (hj : j ∈ patch p.d 0 (2*(side p.G/M))) :
    onSites σ e (density A p j) = density A p' (i + p'.q (p.line j)) := by
  have ht : ‖xy (p.line j)‖ ≤ 2*(side p.G/M) := p.shortest.ball.mp hj
  have he (k : Fin 3) : e (j-p.z k) = i+p'.q (p.line j)-p'.z k := by
    have hn : 3*‖xy (p.line j - step k)‖ < side p.G/J := by
      rw [xy_sub]
      linarith [step_short k,c.radius p,a.large,a.size.one,norm_sub_le (xy (p.line j)) (xy (step k))]
    have hu := p.nearest.unique a.space hn
    rw [map_sub,p.shortest.section'] at hu
    rw [h,Period.z,Period.z,Function.comp_apply,Function.comp_apply,hu,map_sub,add_sub_assoc]
  simp only [density,weave,atom,map_sum,map_smul,point_natural,he]

lemma outside_split {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    (f : I ↪ Site) (g : K ↪ Site) (e : I ↪ K) (h : e.trans g = f) (A : Model σ ι) :
    ∃ Z : Op F, r.localH A g = r.localH A f + Z ∧ ∀ X, Commute Z (r.π f X) := by
  subst f
  refine ⟨∑ z ∈ touch g (inc A.S) \ touch (e.trans g) (inc A.S), r.atSite A z,?_,?_⟩
  · rw [Representation.localH,Representation.localH,add_comm (∑ _ ∈ touch (e.trans g) _, _),
      Finset.sum_sdiff (touch_trans e g (inc A.S))]
  · exact fun X => Commute.sum_left _ _ _ fun z hz =>
      r.outside A _ (Finset.mem_sdiff.mp hz).2 X

end Spin

end Holsm
