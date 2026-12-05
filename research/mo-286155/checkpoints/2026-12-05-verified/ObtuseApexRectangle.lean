import ObtuseApexChart
import ReflectingApexDrift

namespace OMA.S_mo_286155.ObtuseApexChart

open MirrorAffineBounds MirrorInteriorLeg
open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim

structure Configuration (ms : Fin 4 → Mirror) (q K : ℝ) : Prop where
  layout : Layout ms (-6) q 1 K
  qpos : 0<q
  qle : q≤11/10
  leftSpan : ∀ h∈Set.Icc (0:ℝ) (1/4), ((-6)*h,h)∈(ms 0).closedSegment
  nearSpan : ∀ c∈Set.Icc (-3/2:ℝ) (-1/2), (c,1)∈(ms 2).closedSegment

def LeftPoint (z : Point) : Prop := z.1=(-6)*z.2 ∧ 0<z.2 ∧ z.2≤1/4
def NearPoint (z : Point) : Prop := z.2=1 ∧ z.1∈Set.Icc (-3/2:ℝ) (-1/2)

private theorem left_inside {z : Point} {q : ℝ} (pos : 0<q) (h : LeftPoint z) :
    InTriangle (-6) q 1 z ∧ sideValue q z<0 ∧ z.2<1 := by
  have height : z.2<1 := h.2.2.trans_lt (by norm_num)
  have right : sideValue q z<0 := by
    unfold sideValue
    rw [h.1]
    nlinarith only [h.2.1,mul_pos pos h.2.1]
  exact ⟨⟨by simp [sideValue,h.1],right.le,height.le⟩,right,height⟩

private theorem near_inside {z : Point} {q : ℝ} (pos : 0<q) (h : NearPoint z) :
    InTriangle (-6) q 1 z ∧ 0<sideValue (-6) z ∧ sideValue q z<0 := by
  have p : 0<sideValue (-6) z := by
    unfold sideValue
    rw [h.1]
    linarith only [h.2.1]
  have q : sideValue q z<0 := by
    unfold sideValue
    rw [h.1]
    linarith only [h.2.2,pos]
  exact ⟨⟨p.le,q.le,h.1.le⟩,p,q⟩

private theorem arrive (f : Chart) (x y a b : ℝ) :
    advance (f.atClock x y a).origin (f.direction x y) (b-a)=(f.atClock x y b).origin := by
  apply Prod.ext <;> dsimp [Chart.atClock,advance] <;> ring

def stepCheck (box : Box) (f : Chart) (wall : Wall) (old : Affine) : Bool :=
  let u := f.clock wall
  let d := denominator u
  decide (f.rate wall≠0) && box.positive (u.sub old) &&
    (match wall with
    | .left => box.positive (f.numY u) && box.nonnegative ((d.scale (1/4)).sub (f.numY u))
    | .near => box.nonnegative ((f.numX u).add (d.scale (3/2))) &&
               box.nonnegative ((d.scale (-1/2)).sub (f.numX u)))

private theorem check_step {box : Box} {f : Chart} {wall : Wall} {old : Affine} {x y : ℝ}
    (probe : stepCheck box f wall old=true) (within : box.contains x y)
    (last : 0≤old.value x y) :
    let u := f.clock wall
    old.value x y<u.value x y ∧
      (match wall with
        | .left => LeftPoint (f.ray x y (u.value x y)).origin ∧ sideValue (-6) (f.direction x y)≠0
        | .near => NearPoint (f.ray x y (u.value x y)).origin ∧ (f.direction x y).2≠0) := by
  dsimp only [stepCheck] at probe
  simp only [Bool.and_eq_true,decide_eq_true_eq] at probe
  obtain ⟨⟨rate,ord⟩,position⟩ := probe
  let u := f.clock wall
  have ordered : old.value x y<u.value x y := by
    have positive := Box.positive_real ord within
    simpa only [Affine.value_sub,sub_pos] using positive
  have uPos : 0≤u.value x y := last.trans ordered.le
  have den : 0<(denominator u).value x y := by
    simp only [denominator,Affine.value_add,Affine.value_lit,Rat.cast_one]
    linarith only [uPos]
  have h := candidate_line rate uPos
  have image := homogenize f u uPos
  refine ⟨ordered,?_⟩
  cases wall with
  | left =>
    have bounds := (Bool.and_eq_true _ _).mp position
    have yPos := Box.positive_real bounds.1 within
    have yHigh := Box.nonnegative_real bounds.2 within
    have value : (f.numY u).value x y≤(1/4:ℝ)*(denominator u).value x y := by
      simpa only [Affine.value_sub,Affine.value_scale,sub_nonneg,Rat.cast_div,Rat.cast_one,
        Rat.cast_ofNat] using yHigh
    refine ⟨⟨h.1,?_,?_⟩,h.2⟩
    · change 0<(f.ray x y (u.value x y)).origin.2
      rw [image]
      exact div_pos yPos den
    · change (f.ray x y (u.value x y)).origin.2≤1/4
      rw [image]
      exact (div_le_iff₀ den).mpr value
  | near =>
    have bounds := (Bool.and_eq_true _ _).mp position
    have xLow := Box.nonnegative_real bounds.1 within
    have xHigh := Box.nonnegative_real bounds.2 within
    have low : (-3/2:ℝ)*(denominator u).value x y≤(f.numX u).value x y := by
      simp only [Affine.value_add,Affine.value_scale,Rat.cast_div,Rat.cast_ofNat] at xLow
      linarith only [xLow]
    have high : (f.numX u).value x y≤(-1/2:ℝ)*(denominator u).value x y := by
      simpa only [Affine.value_sub,Affine.value_scale,sub_nonneg,Rat.cast_div,Rat.cast_neg,
        Rat.cast_one,Rat.cast_ofNat] using xHigh
    refine ⟨⟨h.1,?_⟩,h.2⟩
    change (f.ray x y (u.value x y)).origin.1∈Set.Icc (-3/2:ℝ) (-1/2)
    rw [image]
    exact ⟨(le_div_iff₀ den).mpr low,(div_le_iff₀ den).mpr high⟩

private theorem open_left {ms : Fin 4 → Mirror} {q K : ℝ} (geo : Configuration ms q K)
    {f : Chart} {x y a b : ℝ} (ordered : a<b)
    (start : InTriangle (-6) q 1 (f.atClock x y a).origin)
    (leftStrict : 0<sideValue (-6) (f.atClock x y a).origin)
    (stop : LeftPoint (f.atClock x y b).origin)
    (rate : sideValue (-6) (f.direction x y)≠0) :
    ClosedFirst ms (f.atClock x y a) 0 (b-a) := by
  let z := (f.atClock x y b).origin
  change LeftPoint z at stop
  have land : advance (f.atClock x y a).origin (f.atClock x y a).direction (b-a)=z :=
    arrive f x y a b
  have target : z=((-6)*z.2,z.2) := Prod.ext stop.1 rfl
  have present : z∈(ms 0).closedSegment := target.symm ▸ geo.leftSpan _ ⟨stop.2.1.le,stop.2.2⟩
  have hit : ClosedContact (f.atClock x y a) (ms 0) (b-a) :=
    ⟨sub_pos.mpr ordered,land.symm ▸ present,transverse_to_tilt geo.layout.left rate⟩
  obtain ⟨inside,qr,height⟩ := left_inside geo.qpos stop
  apply first_of_leg geo.layout hit start
  · rwa [show advance (f.atClock x y a).origin (f.atClock x y a).direction (b-a)=z from land]
  · exact Or.inl leftStrict
  · exact Or.inr (land.symm ▸ qr)
  · exact Or.inr (land.symm ▸ height)

private theorem open_near {ms : Fin 4 → Mirror} {q K : ℝ} (geo : Configuration ms q K)
    {f : Chart} {x y a b : ℝ} (ordered : a<b)
    (start : LeftPoint (f.atClock x y a).origin) (stop : NearPoint (f.atClock x y b).origin)
    (rate : (f.direction x y).2≠0) :
    ClosedFirst ms (f.atClock x y a) 2 (b-a) := by
  let z := (f.atClock x y b).origin
  change NearPoint z at stop
  have land : advance (f.atClock x y a).origin (f.atClock x y a).direction (b-a)=z :=
    arrive f x y a b
  have target : z=(z.1,1) := Prod.ext rfl stop.1
  have present : z∈(ms 2).closedSegment := target.symm ▸ geo.nearSpan _ stop.2
  have transverse : (ms 2).sideRate (f.direction x y)≠0 :=
    sub_ne_zero.mpr ((ObtuseFarClip.horizontal_rate geo.layout.near _).mpr rate)
  have hit : ClosedContact (f.atClock x y a) (ms 2) (b-a) :=
    ⟨sub_pos.mpr ordered,land.symm ▸ present,transverse⟩
  obtain ⟨inside,qr,height⟩ := left_inside geo.qpos start
  obtain ⟨tail,pStrict,_⟩ := near_inside geo.qpos stop
  exact first_of_leg geo.layout hit inside (land.symm ▸ tail) (Or.inr (land.symm ▸ pStrict))
    (Or.inl qr) (Or.inl height)

def Chart.dx (f : Chart) : Affine := (Affine.lit f.tx).sub f.ox
def Chart.dy (f : Chart) : Affine := (Affine.lit f.ty).sub f.oy

def finalCheck (box : Box) (f : Chart) : Bool :=
  let n := f.bounce .left
  decide (f.tx=0) && decide (f.ty=0) &&
    box.positive (n.dx.add (n.dy.scale (11/10))) && box.positive (n.dx.sub (n.dy.scale (11/10)))

private theorem finish {ms : Fin 4 → Mirror} {q K : ℝ} (geo : Configuration ms q K)
    {box : Box} {f : Chart} {x y a : ℝ} (p : box.contains x y)
    (ready : InTriangle (-6) q 1 (f.ray x y a).origin)
    (pStrict : 0<sideValue (-6) (f.ray x y a).origin)
    (qStrict : sideValue q (f.ray x y a).origin<0)
    (nonnegative : 0≤a) (rules : finalCheck box f=true) :
    EscapesWithReflectingTips ms (f.ray x y a) := by
  have tv : time a<1 := (div_lt_iff₀ (by linarith : 0<1+a)).mpr (by linarith)
  dsimp only [finalCheck] at rules
  simp only [Bool.and_eq_true,decide_eq_true_eq] at rules
  obtain ⟨⟨⟨tx,ty⟩,both⟩,outside⟩ := rules
  have zeroTarget : f.target=(0,0) := by simp [Chart.target,tx,ty]
  have one : (f.atClock x y 1).origin=(0,0) := by
    rw [←zeroTarget]
    apply Prod.ext <;> dsimp [Chart.atClock,Chart.direction,advance] <;> ring
  have arrives := arrive f x y (time a) 1
  rw [one] at arrives
  have present : (0,0)∈(ms 0).closedSegment := by
    simpa using geo.leftSpan 0 (by norm_num : (0:ℝ)∈Set.Icc 0 (1/4))
  have transverse : sideValue (-6) (f.direction x y)≠0 := by
    intro stopped
    have z := sideValue_advance (-6) (f.ray x y a).origin (f.direction x y) (1-time a)
    change sideValue (-6)
      (advance (f.atClock x y (time a)).origin (f.direction x y) (1-time a)) = _ at z
    rw [arrives,stopped] at z
    simp [sideValue] at z
    apply pStrict.ne'
    unfold sideValue
    linarith only [z]
  have contact : ClosedContact (f.ray x y a) (ms 0) (1-time a) :=
    ⟨sub_pos.mpr tv,arrives.symm ▸ present,transverse_to_tilt geo.layout.left transverse⟩
  have first := first_of_leg geo.layout contact ready
    (by rw [show advance (f.ray x y a).origin (f.ray x y a).direction (1-time a)=(0,0) from arrives]
        simp [InTriangle,sideValue])
    (Or.inl pStrict) (Or.inl qStrict) (Or.inr (arrives.symm ▸ (by norm_num : (0:ℝ)<1)))
  let w := (f.bounce .left).direction x y
  have positiveSum : 0<w.1+(11/10:ℝ)*w.2 := by
    simpa [w,Chart.dx,Chart.dy,Chart.direction,Chart.target,Chart.origin] using Box.positive_real both p
  have gap : 0<w.1-(11/10:ℝ)*w.2 := by
    simpa [w,Chart.dx,Chart.dy,Chart.direction,Chart.target,Chart.origin] using Box.positive_real outside p
  have speed : |(11/10:ℝ)*w.2|<w.1 :=
    abs_lt.mpr ⟨by linarith only [positiveSum],by linarith only [gap]⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(11/10:ℝ))] at speed
  have faster : q*|w.2|<w.1 :=
    (mul_le_mul_of_nonneg_right geo.qle (abs_nonneg _)).trans_lt speed
  have next : afterHit (f.ray x y a) (ms 0) (1-time a)=(⟨(0,0),w⟩ : Ray) := by
    change (⟨advance (f.atClock x y (time a)).origin (f.direction x y) (1-time a),
      reflected (ms 0) (f.direction x y)⟩ : Ray)=_
    have turn : w=reflected (ms 0) (f.direction x y) := direction_after f geo.layout .left x y
    rw [arrives,←turn]
  have tail := ReflectingApexDrift.escape geo.layout (by norm_num) geo.qpos (by norm_num)
    (r := ⟨(0,0),w⟩) (Or.inl rfl) faster
  rw [←next] at tail
  exact ObtuseDirectTipEscape.reflect_and_escape first tail

def check (box : Box) : ℕ → Chart → Affine → Bool
  | 0, f, _ => finalCheck box f
  | k+1, f, old =>
    let a := f.clock .left
    let g := f.bounce .left
    let b := g.clock .near
    stepCheck box f .left old && stepCheck box g .near a && check box k (g.bounce .near) b

theorem escapes_of_check {ms : Fin 4 → Mirror} {q K : ℝ} (geo : Configuration ms q K)
    {box : Box} {k : ℕ} {f : Chart} {old : Affine} {x y : ℝ} (within : box.contains x y)
    (last : 0≤old.value x y) (done : check box k f old=true)
    (ready : InTriangle (-6) q 1 (f.ray x y (old.value x y)).origin)
    (pStrict : 0<sideValue (-6) (f.ray x y (old.value x y)).origin)
    (qStrict : sideValue q (f.ray x y (old.value x y)).origin<0) :
    EscapesWithReflectingTips ms (f.ray x y (old.value x y)) := by
  induction k generalizing f old with
  | zero => exact finish geo within ready pStrict qStrict last done
  | succ k ih =>
    obtain ⟨⟨first,second⟩,rest⟩ := by simpa only [check,Bool.and_eq_true] using done
    let a := f.clock .left
    let g := f.bounce .left
    let b := g.clock .near
    obtain ⟨ordered,atLeft,leftRate⟩ := check_step first within last
    have aPos : 0≤a.value x y := last.trans ordered.le
    have firstBounce := open_left geo (time_order last ordered) ready pStrict atLeft leftRate
    have firstAfter := after_contact f geo.layout .left x y _ _ firstBounce.1
    have fixedLeft : LeftPoint (g.ray x y (a.value x y)).origin := by
      change LeftPoint ((f.bounce .left).atClock x y (time (a.value x y))).origin
      rw [←firstAfter]
      change LeftPoint (advance (f.atClock x y (time (old.value x y))).origin (f.direction x y)
        (time (a.value x y)-time (old.value x y)))
      rw [arrive f x y (time (old.value x y)) (time (a.value x y))]
      exact atLeft
    obtain ⟨later,atNear,nearRate⟩ := check_step second within aPos
    have bPos : 0≤b.value x y := aPos.trans later.le
    have secondBounce := open_near geo (time_order aPos later) fixedLeft atNear nearRate
    have secondAfter := after_contact g geo.layout .near x y _ _ secondBounce.1
    have fixedNear : NearPoint ((g.bounce .near).ray x y (b.value x y)).origin := by
      change NearPoint ((g.bounce .near).atClock x y (time (b.value x y))).origin
      rw [←secondAfter]
      change NearPoint (advance (g.atClock x y (time (a.value x y))).origin (g.direction x y)
        (time (b.value x y)-time (a.value x y)))
      rw [arrive g x y (time (a.value x y)) (time (b.value x y))]
      exact atNear
    obtain ⟨ok,pSide,qSide⟩ := near_inside geo.qpos fixedNear
    have tail := ih bPos rest ok pSide qSide
    change EscapesWithReflectingTips ms ((g.bounce .near).atClock x y (time (b.value x y))) at tail
    rw [←secondAfter] at tail
    have afterFirst := ObtuseDirectTipEscape.reflect_and_escape secondBounce tail
    change EscapesWithReflectingTips ms ((f.bounce .left).atClock x y (time (a.value x y))) at afterFirst
    rw [←firstAfter] at afterFirst
    exact ObtuseDirectTipEscape.reflect_and_escape firstBounce afterFirst

def sourceBox : Box := ⟨1/5,11/20,13/20,4/5⟩

def apexAim : Chart := ⟨Affine.x,Affine.y,-10283280/1874161,-9485280/1874161⟩

theorem four_pairs_checked : check sourceBox 4 apexAim (Affine.lit 0)=true := by decide +kernel

theorem four_pairs_escape {ms : Fin 4 → Mirror} {q K x y : ℝ} (geo : Configuration ms q K)
    (source : sourceBox.contains x y) (withinRight : x<q*y) :
    EscapesWithReflectingTips ms ⟨(x,y),((-10283280:ℝ)/1874161-x,(-9485280:ℝ)/1874161-y)⟩ := by
  have z : (apexAim.ray x y ((Affine.lit 0).value x y)) =
      ⟨(x,y),((-10283280:ℝ)/1874161-x,(-9485280:ℝ)/1874161-y)⟩ := by
    norm_num [apexAim,Chart.ray,Chart.atClock,Chart.origin,Chart.direction,Chart.target,time,advance]
  have box := source
  norm_num [sourceBox,Box.contains] at box
  have pPos : 0<sideValue (-6) (x,y) := by
    dsimp [sideValue]
    linarith only [box.1,box.2.2.1]
  have qNeg : sideValue q (x,y)<0 := sub_neg.mpr withinRight
  rw [←z]
  apply escapes_of_check geo source (by simp) four_pairs_checked
  · rw [z]
    exact ⟨pPos.le,qNeg.le,box.2.2.2.trans (by norm_num)⟩
  · rwa [z]
  · rwa [z]

/-- Under either source or height bound, the two far-corner aims
force the near span needed for the four-pair path. -/
theorem near_span_from_far_corner_aims {m : Mirror} {q K x y : ℝ}
    (line : base m 1) (qPos : 0<q) (height : 1<K) (coverage : K≤2 ∨ x+6*y≤9/2)
    (source : sourceBox.contains x y) (withinRight : x<q*y)
    (leftAim : (x+(1-y)*((-6)*K-x)/(K-y),1)∈m.closedSegment)
    (rightAim : (x+(1-y)*(q*K-x)/(K-y),1)∈m.closedSegment) :
    ∀ t∈Set.Icc (-3/2:ℝ) (-1/2), (t,1)∈m.closedSegment := by
  have b := source
  norm_num [sourceBox,Box.contains] at b
  have yLow : y<1 := b.2.2.2.trans_lt (by norm_num)
  have d : 0<K-y := sub_pos.mpr (yLow.trans height)
  have n : 0<1-y := sub_pos.mpr yLow
  have leftBound : x+(1-y)*((-6)*K-x)/(K-y)≤(-3/2:ℝ) := by
    rw [show x+(1-y)*((-6)*K-x)/(K-y)= -6+(K-1)*(x+6*y)/(K-y) by
      field_simp [d.ne']; ring]
    have bound : (K-1)*(x+6*y)/(K-y)≤(9/2:ℝ) := by
      apply (div_le_iff₀ d).mpr
      rcases coverage with heightCap | sourceCap
      · have ordered := mul_le_mul_of_nonneg_left
          (show x+6*y≤(107/20:ℝ) by linarith only [b.2.1,b.2.2.2])
          (sub_nonneg.mpr height.le)
        nlinarith only [ordered,heightCap,b.2.2.2]
      · have ordered := mul_le_mul_of_nonneg_left sourceCap (sub_nonneg.mpr height.le)
        linarith only [ordered,yLow]
    linarith only [bound]
  have rightBound : (-1/2:ℝ)≤x+(1-y)*(q*K-x)/(K-y) := by
    have qDifference := mul_lt_mul_of_pos_left (yLow.trans height) qPos
    have positive : 0≤(1-y)*(q*K-x)/(K-y) :=
      div_nonneg (mul_nonneg n.le (sub_nonneg.mpr (withinRight.trans qDifference).le)) d.le
    linarith only [positive,b.1]
  have low := ((ObtuseCornerReduction.horizontal_closed line _).mp leftAim).1
  have high := ((ObtuseCornerReduction.horizontal_closed line _).mp rightAim).2
  intro t inSpan
  exact (ObtuseCornerReduction.horizontal_closed line t).mpr
    ⟨low.trans (leftBound.trans inSpan.1),inSpan.2.trans (rightBound.trans high)⟩

#print axioms four_pairs_checked
#print axioms four_pairs_escape
#print axioms near_span_from_far_corner_aims

end OMA.S_mo_286155.ObtuseApexChart
