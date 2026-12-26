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

lemma ball_card (h : NoWrap p.q R) {s : ℝ} (hs : 2*s < R) :
    (patch p.d 0 s).card = (squareZ s).card := by
  have he : patch p.d 0 s = (squareZ s).image p.q := by
    ext i
    rw [Finset.mem_image]
    constructor
    · intro hi
      exact ⟨_,mem_square.mpr (p.shortest.ball.mp hi),p.shortest.section' i⟩
    · rintro ⟨u,hu,rfl⟩
      exact p.shortest.ball.mpr ((p.shortest.short _).trans (mem_square.mp hu))
  rw [he]
  exact Finset.card_image_of_injOn fun _ hu _ hv e =>
    h.injective e (by linarith [mem_square.mp hu,mem_square.mp hv])

lemma ball_bounds (h : NoWrap p.q R) {s : ℝ} (hs : 2*s < R) (hs' : 1 ≤ s) :
    (2*s-1)^2 ≤ ((patch p.d 0 s).card:ℝ) ∧ ((patch p.d 0 s).card:ℝ) ≤ (2*s+1)^2 := by
  rw [ball_card h hs]
  have hf := Int.floor_nonneg.mpr (show 0 ≤ s by linarith)
  refine ⟨?_,(card_square (by linarith)).2⟩
  rw [squareZ,Finset.card_product,Int.card_Icc,← sq,Nat.cast_pow,← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega)]
  push_cast
  apply pow_le_pow_left₀ (by linarith)
  linarith [Int.lt_floor_add_one s]

def fraction (J : ℝ) : ℝ := (2/(100*J))^2

lemma fraction_pos (h : 0 < J) : 0 < fraction J := by unfold fraction; positivity

structure Exhaustion (A : Model σ ι) (J M : ℝ) where
  P : ℕ → Period
  ctl : Controls A J M
  regular : ∀ i, Regular A (P i) J
  large : Tendsto (fun i => side (P i).G) atTop atTop
  enough : ∀ i, 100*M ≤ side (P i).G/J

lemma Controls.exhaustion (c : Controls A J M) : Nonempty (Exhaustion A J M) := by
  obtain ⟨P,hP,hL⟩ := squares c.size
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((hL.atTop_div_const c.size.pos).eventually (eventually_ge_atTop (100*M)))
  exact ⟨⟨fun i => P (i+n),c,fun i => hP _,hL.comp (tendsto_add_atTop_nat n),
    fun i => hn _ (Nat.le_add_left n i)⟩⟩

namespace Exhaustion

variable (e : Exhaustion A J M)

lemma grow : Tendsto (fun i => side (e.P i).G/J) atTop atTop := e.large.atTop_div_const e.ctl.size.pos

lemma wide : Tendsto (fun i => breadth (e.P i).d) atTop atTop :=
  tendsto_atTop_mono (fun i => ((e.P i).shortest.width (e.regular i).space
    (e.regular i).shape.size).1) (e.grow.atTop_div_const (by norm_num))

lemma border_limit (s a : ℝ) :
    Tendsto (fun i => (2*(side (e.P i).G/J/100+s)+a)^2/vol (e.P i).G)
      atTop (𝓝 (fraction J)) := by
  have ht := ((tendsto_const_nhds (x:=2/(100*J))).add
    ((tendsto_const_nhds (x:=2*s+a)).div_atTop e.large)).pow 2
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← side_sq,← div_pow]
  have hj := e.ctl.size.pos
  have hl := side_pos (e.P i).G
  congr 1
  field_simp
  ring

lemma density (s : ℝ) :
    Tendsto (fun i => ((patch (e.P i).d 0 (side (e.P i).G/J/100+s)).card:ℝ)/vol (e.P i).G)
      atTop (𝓝 (fraction J)) := by
  have hh : ∀ᶠ i in atTop, (2*(side (e.P i).G/J/100+s)-1)^2 ≤
      ((patch (e.P i).d 0 (side (e.P i).G/J/100+s)).card:ℝ) ∧
      ((patch (e.P i).d 0 (side (e.P i).G/J/100+s)).card:ℝ) ≤ (2*(side (e.P i).G/J/100+s)+1)^2 := by
    filter_upwards [e.grow.eventually (eventually_ge_atTop (200*(1+|s|)))] with i hi
    exact ball_bounds (e.regular i).space (by linarith [le_abs_self s,abs_nonneg s])
      (by linarith [neg_le_abs s,abs_nonneg s])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (e.border_limit s (-1)) (e.border_limit s 1)
    (hh.mono fun i hi => ?_) (hh.mono fun i hi => ?_)
  · simpa only [sub_eq_add_neg] using div_le_div_of_nonneg_right hi.1 (vol_pos (e.P i).G).le
  · exact div_le_div_of_nonneg_right hi.2 (vol_pos _).le

lemma ratio : Tendsto (fun i => ((core (e.P i) J).card:ℝ)/vol (e.P i).G)
    atTop (𝓝 (fraction J)) := by simpa only [core,add_zero] using e.density 0

omit [Fintype ι] in
lemma rim_spec (b : RegionBlock F ι) (R : ℝ) (i : b.G) (h : i ∈ b.rim R) :
    (∃ y ∈ b.inside, sep b.d i y ≤ R) ∧ ¬ (∀ j, sep b.d i j ≤ R → j ∈ b.inside) := by
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp h).2
  exact ⟨ha,fun hc => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)⟩

lemma rim_bound (a : Room A p J) (h : 0 < R) :
    (((block r a).rim R).card:ℝ) ≤ ((patch p.d 0 (side p.G/J/100+R)).card:ℝ) -
      ((patch p.d 0 (side p.G/J/100+ -R)).card:ℝ) := by
  let S := patch p.d 0 (side p.G/J/100+ -R)
  let T := patch p.d 0 (side p.G/J/100+R)
  have hs : S ⊆ T := fun _ hi => patch_iff.mpr (by linarith [patch_iff.mp hi])
  have he : (block r a).rim R ⊆ T \ S := by
    intro x hx
    obtain ⟨⟨y,hy,ha⟩,hb⟩ := rim_spec _ _ _ hx
    have hh : sep p.d 0 y ≤ side p.G/J/100 := patch_iff.mp hy
    change sep p.d x y ≤ R at ha
    apply Finset.mem_sdiff.mpr
    refine ⟨patch_iff.mpr ?_,fun hx' => hb ?_⟩
    · linarith [a.grid.tri 0 y x,a.grid.sep_symm y x]
    · intro z hz
      change sep p.d x z ≤ R at hz
      exact patch_iff.mpr (by linarith [patch_iff.mp hx',a.grid.tri 0 x z])
  have hc := Finset.card_le_card he
  rw [Finset.card_sdiff_of_subset hs] at hc
  exact (Nat.cast_le.mpr hc).trans_eq (Nat.cast_sub (Finset.card_le_card hs))

lemma thin (R : ℝ) (h : 0 < R) :
    Tendsto (fun i => (((block r (e.regular i).room).rim R).card:ℝ)/vol (e.P i).G)
      atTop (𝓝 0) := by
  have ht := (e.density R).sub (e.density (-R))
  rw [sub_self] at ht
  refine squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (vol_pos _).le) (fun i => ?_) ht
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (rim_bound r (e.regular i).room h) (vol_pos _).le

end Exhaustion

end Spin

end Holsm
