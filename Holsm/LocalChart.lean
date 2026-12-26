module

public import Holsm.Chart
public import Holsm.Modulated

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}

namespace Shortest

variable {G' : Type} [AddCommGroup G'] [Fintype G']
  {q' : Site →+ G'} {l' : G' → Site}

theorem chart (s : Shortest q l) (s' : Shortest q' l') (hr : 0 ≤ R)
    (hn : NoWrap q (8*R+1)) (hn' : NoWrap q' (8*R+1)) :
    Chart (disp l) (disp l') (q' ∘ l) R := by
  have hh {x} (hx : x ∈ patch (disp l) 0 (2*R)) : ‖xy (l x)‖ ≤ 2*R := s.ball.mp hx
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · have he : l 0 = 0 := xy_injective (s.zero.trans xy_zero.symm)
    simp [he]
  · intro x hx
    exact s'.ball.mpr ((s'.short _).trans (hh hx))
  · intro x hx y hy he
    have hu := hn'.injective (u:=l x) (v:=l y) he (by linarith [hh hx,hh hy])
    simpa only [s.section'] using congrArg q hu
  · intro y hy
    have he : ‖xy (l' y)‖ ≤ 2*R := s'.ball.mp hy
    refine ⟨q (l' y),s.ball.mpr ((s.short _).trans he),?_⟩
    rw [Function.comp_apply,hn.unique s (by linarith),s'.section']
  · intro x hx y hy
    have he : 2*‖xy (l x-l y)‖ < 8*R+1 := by
      rw [xy_sub]
      linarith [hh hx,hh hy,norm_sub_le (xy (l x)) (xy (l y))]
    have he₁ := hn.unique s he
    rw [map_sub,s.section',s.section'] at he₁
    rw [sep,sep,Function.comp_apply,Function.comp_apply,← map_sub,
      disp,disp,he₁,hn'.unique s' he]

end Shortest

end Holsm
