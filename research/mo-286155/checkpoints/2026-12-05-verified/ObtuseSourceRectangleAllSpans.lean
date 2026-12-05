import ObtuseReferenceAllSpans
import ObtuseMixedCapBand
import ObtuseAlternatingApexOrder
import ObtuseAdaptiveApexScaled

namespace OMA.S_mo_286155.ObtuseSourceRectangleAllSpans

open TrapezoidBase MirrorInteriorLeg MirrorTipConventions MirrorEndpointEvents ObtuseWedgePhase
open ReflectingPolynomialCertificate
open ObtuseLowerCornerAngularInterval (range_fits_of_endpoint_bounds)
open ObtuseIntermediateProbeEscape (mix_parameter)
open ObtuseMixedCapBand (escape_or_left_coverage_of_right_tilt first_at_apex_of_lower_clear)
open ObtuseDirectTipAim (level_at_closed_point)
open ObtuseAlternatingApexOrder (first_descending_left first_ascending_lower)

private def leftSpan : Option (Linear × Linear) := some (.const 0,.const (4/5))

private def leftRange : ContactRange := ⟨.tilt (-9),⟨none,none⟩,leftSpan⟩

private def lowerRange : ContactRange :=
  ⟨.flat (.const 1),⟨none,none⟩,some (.const (-7),.const (-27/10))⟩

private def sourceX : SourceBox.Corner → ℚ
  | .sw | .nw => 53/10
  | .se | .ne => 57/10

private def sourceY : SourceBox.Corner → ℚ
  | .sw | .se => 19/20
  | .nw | .ne => 99/100

private def target : ℚ × ℚ := ObtuseMixedCapAim.alternatingTarget 1 (List.replicate 12 2)

private def start : SourceBox.BoxRay := fun i =>
  let x := sourceX i
  let y := sourceY i
  let dx := target.1-x
  let dy := target.2-y
  ⟨⟨(Linear.const x).quad,(Linear.const y).quad,.const 1⟩,
    (.const dx,.const dy),(Linear.const (x*target.2-y*target.1)).quad⟩

private theorem start_origin (p : SourceBox.Parameter) :
    (SourceBox.rayAt p start).origin=
      (SourceBox.mix p.x (53/10) (57/10),SourceBox.mix p.y (19/20) (99/100)) := by
  apply Prod.ext <;>
    simp [SourceBox.rayAt,SourceBox.pointAt,SourceBox.lin,SourceBox.quad,
      SourceBox.blend,SourceBox.mix,start,sourceX,sourceY,Linear.const,Linear.quad,Linear.at,Quadratic.at] <;> ring

private theorem start_valid (p : SourceBox.Parameter) : SourceBox.valid p start := by
  constructor
  · norm_num [SourceBox.lin,start,Linear.const,Linear.at]
  · rw [start_origin]
    simp [SourceBox.rayAt,SourceBox.lin,SourceBox.quad,SourceBox.blend,SourceBox.mix,
      start,sourceX,sourceY,Linear.const,Linear.quad,Linear.at,Quadratic.at,angular,ObtuseLowerGapMap.moment]
    ring

private def afterLeft (r : SourceBox.BoxRay) : SourceBox.BoxRay :=
  SourceBox.requiredBounce leftRange.face (-1) r

private def afterPair (r : SourceBox.BoxRay) : SourceBox.BoxRay :=
  SourceBox.requiredBounce lowerRange.face 1 (afterLeft r)

private def checkRoute : ℕ → SourceBox.BoxRay → Bool
  | 0,r => SourceBox.apexDeparture (-9) 8 1 leftSpan r
  | n+1,r => SourceBox.requiredContact leftRange r (-1) &&
      SourceBox.requiredContact lowerRange (afterLeft r) 1 && checkRoute n (afterPair r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (SourceBox.moves start && checkRoute 12 start)=true := by
  decide +kernel

private theorem fits_of_coverage {ms : Fin 4 → Mirror} {q K u : ℝ}
    (geo : Layout ms (-9) q 1 K)
    (leftLow : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0)
    (leftHigh : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (lowerLow : min (ms 2).startPoint.1 (ms 2).endPoint.1≤ -7)
    (lowerHigh : (-27/10:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    leftRange.Fits u (ms 0) ∧ lowerRange.Fits u (ms 2) := by
  constructor
  · apply range_fits_of_endpoint_bounds
    · simpa [leftRange,Support.fits] using geo.left
    · simp [leftRange,Bounds.holds]
    · intro lo hi tag
      simp [leftRange,leftSpan] at tag
      obtain ⟨rfl,rfl⟩ := tag
      simpa [leftRange,Support.coordReal,Linear.const,Linear.at] using And.intro leftLow leftHigh
  · apply range_fits_of_endpoint_bounds
    · simpa [lowerRange,Support.fits,Linear.const,Linear.at] using geo.near
    · simp [lowerRange,Bounds.holds]
    · intro lo hi tag
      simp [lowerRange] at tag
      obtain ⟨rfl,rfl⟩ := tag
      simpa [lowerRange,Support.coordReal,Linear.const,Linear.at,neg_div] using
        And.intro lowerLow lowerHigh

private theorem route_sound {ms : Fin 4 → Mirror} {q K : ℝ}
    (geo : Layout ms (-9) q 1 K) (qLow : 5≤q) (qHigh : q≤8)
    (p : SourceBox.Parameter) (fitLeft : leftRange.Fits p.u (ms 0))
    (fitLower : lowerRange.Fits p.u (ms 2)) (n : ℕ) {r : SourceBox.BoxRay}
    (good : SourceBox.valid p r)
    (above : (4/5:ℝ)<(SourceBox.rayAt p r).origin.2)
    (below : (SourceBox.rayAt p r).origin.2≤1)
    (west : sideValue q (SourceBox.rayAt p r).origin<0) (test : checkRoute n r=true) :
    EscapesWithReflectingTips ms (SourceBox.rayAt p r) := by
  induction n generalizing r with
  | zero =>
    obtain ⟨t,hit,apex,_,_,down,_,_,up,fast⟩ :=
      SourceBox.apex_departure_sound p fitLeft good test
    let a := SourceBox.rayAt p r
    let out := afterHit a (ms 0) t
    have first := first_at_apex_of_lower_clear geo hit apex west
      (below.trans geo.heights.le) down (by
        intro s contact
        have level := level_at_closed_point geo.near contact.2.1
        change a.origin.2+s*a.direction.2=1 at level
        linarith only [below,level,mul_neg_of_pos_of_neg contact.1 down])
    have origin : out.origin=(0,0) := apex
    have rate : q*out.direction.2<out.direction.1 :=
      (mul_le_mul_of_nonneg_right qHigh up.le).trans_lt (by simpa using fast)
    have escape := ObtuseUpperLeftDeparture.both_escape_from_closed_east_side geo
      (r := out) (by norm_num) (by linarith only [qLow]) (by norm_num)
      (by linarith only [qLow]) (by simp [origin,sideValue]) (by simp [origin,sideValue]) up rate
    exact ObtuseCapTipHandoff.prepend_closed_prefix (.hit first (.nil _)) escape.1
  | succ n ih =>
    simp only [checkRoute,Bool.and_eq_true] at test
    obtain ⟨⟨leftCheck,lowerCheck⟩,tail⟩ := test
    obtain ⟨t,hit,leftLo,leftHi,leftRay,leftGood⟩ :=
      SourceBox.required_bounce_sound p fitLeft good
        (show leftRange.required=some (.const 0,.const (4/5)) from rfl) leftCheck
    let a := SourceBox.rayAt p r
    let b := SourceBox.rayAt p (afterLeft r)
    have leftRayEq : b=afterHit a (ms 0) t := leftRay
    have low : 0≤(advance a.origin a.direction t).2 := by
      simpa [leftRange,Support.coordReal,Linear.const,Linear.at] using leftLo
    have high : (advance a.origin a.direction t).2≤(4/5:ℝ) := by
      simpa [leftRange,Support.coordReal,Linear.const,Linear.at] using leftHi
    have firstLeft := first_descending_left geo (by linarith only [qLow])
      hit below west low (high.trans_lt above)
    have onLeft : b.origin∈(ms 0).closedSegment := by
      rw [leftRayEq]
      exact hit.2.1
    have bLow : 0≤b.origin.2 := by rw [leftRayEq]; exact low
    have bHigh : b.origin.2<1 := by
      rw [leftRayEq]
      exact high.trans_lt (by norm_num)
    obtain ⟨s,hitLower,_,lowerHi,lowerRay,lowerGood⟩ :=
      SourceBox.required_bounce_sound p fitLower leftGood
        (show lowerRange.required=some (.const (-7),.const (-27/10)) from rfl) lowerCheck
    change (advance b.origin b.direction s).1≤(Linear.const (-27/10)).at p.u at lowerHi
    have xBound : (advance b.origin b.direction s).1≤(-27/10:ℝ) := by
      simpa [Linear.const,Linear.at,neg_div] using lowerHi
    have firstLower := first_ascending_lower geo (by linarith only [qLow])
      hitLower onLeft bLow bHigh (xBound.trans_lt (by linarith only [qLow]))
    let c := SourceBox.rayAt p (afterPair r)
    have lowerRayEq : c=afterHit b (ms 2) s := lowerRay
    have cLevel : c.origin.2=1 := by
      rw [lowerRayEq]
      exact level_at_closed_point geo.near hitLower.2.1
    have cWest : sideValue q c.origin<0 := by
      unfold sideValue
      rw [cLevel,mul_one]
      have cBound : c.origin.1≤(-27/10:ℝ) := by rw [lowerRayEq]; exact xBound
      linarith only [cBound,qLow]
    have cAbove : (4/5:ℝ)<c.origin.2 := by rw [cLevel]; norm_num
    have escape := ih (r := afterPair r) lowerGood cAbove cLevel.le cWest tail
    change EscapesWithReflectingTips ms c at escape
    rw [lowerRayEq,leftRayEq] at escape
    change ClosedFirst ms b 2 s at firstLower
    rw [leftRayEq] at firstLower
    exact ObtuseCapTipHandoff.prepend_closed_prefix (.hit firstLeft (.hit firstLower (.nil _))) escape

private theorem escape_with_coverage {ms : Fin 4 → Mirror} {q K x y : ℝ}
    (geo : Layout ms (-9) q 1 K) (qLow : 5≤q) (qHigh : q≤8) (insideRight : x<q*y)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (leftLow : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0)
    (leftHigh : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (lowerLow : min (ms 2).startPoint.1 (ms 2).endPoint.1≤ -7)
    (lowerHigh : (-27/10:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨a,aBounds,ax⟩ := mix_parameter (by norm_num) xBounds.1 xBounds.2
  obtain ⟨b,bBounds,byEq⟩ := mix_parameter (by norm_num) yBounds.1 yBounds.2
  let p : SourceBox.Parameter := ⟨1,a,b,one_pos,le_rfl,aBounds,bBounds⟩
  obtain ⟨leftFit,lowerFit⟩ := fits_of_coverage (u := p.u) geo leftLow leftHigh lowerLow lowerHigh
  have origin : (SourceBox.rayAt p start).origin=(x,y) := by
    rw [start_origin]
    exact Prod.ext ax byEq
  have above : (4/5:ℝ)<(SourceBox.rayAt p start).origin.2 := by
    rw [origin]
    linarith only [yBounds.1]
  have below : (SourceBox.rayAt p start).origin.2≤1 := by
    rw [origin]
    linarith only [yBounds.2]
  have west : sideValue q (SourceBox.rayAt p start).origin<0 := by
    rw [origin]
    exact sub_neg.mpr insideRight
  obtain ⟨moving,checkEscape⟩ := (Bool.and_eq_true _ _).mp checked
  have escape := route_sound geo qLow qHigh p leftFit lowerFit 12 (start_valid p)
    above below west checkEscape
  have movingRay := SourceBox.moves_at p moving
  cases e : SourceBox.rayAt p start with
  | mk o v =>
    have point : o=(x,y) := by simpa [e] using origin
    subst o
    exact ⟨v,by simpa [e] using movingRay,by simpa [e] using escape⟩

/-- The source may vary throughout the rectangle. The right tilt can
move inward while keeping the source strictly on its interior side. -/
theorem escape_for_rectangle_with_right_tilt {ms : Fin 4 → Mirror} {q K x y : ℝ}
    (geo : Layout ms (-9) q 1 K) (qHigh : q≤8) (right : x<q*y)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (heightBound : (K-1)*(x+9*y-2)≤2*(1-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  obtain ⟨xLo,xHi⟩ := xBounds
  obtain ⟨yLo,yHi⟩ := yBounds
  have xNonneg : 0≤x := by linarith only [xLo]
  have yPos : 0<y := by linarith only [yLo]
  have under : y<1 := by linarith only [yHi]
  have left : (-9)*y<x := by linarith only [xLo,yLo]
  have qPos : 0<q := by
    have product : 0<q*y := by linarith only [right,xLo]
    exact pos_of_mul_pos_left product yPos.le
  have qyBelow : q*y<q := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left under qPos
  have qLow : 5≤q := by linarith only [xLo,right,qyBelow]
  have qyBound : q*y≤8*y := mul_le_mul_of_nonneg_right qHigh yPos.le
  have gap := geo.heights
  have denom := sub_pos.mpr (under.trans gap)
  have margin : (q*q-1)*y≤2*q*x := by
    have loose : q*y≤2*x := by linarith only [qyBound,yHi,xLo]
    have scaled := mul_le_mul_of_nonneg_left loose qPos.le
    nlinarith only [scaled,yPos]
  rcases escape_or_left_coverage_of_right_tilt geo (by linarith only [qLow])
    xNonneg left right under margin (top := 4/5) (by norm_num)
    (by linarith only [yLo]) disjoint with escape | ⟨leftLow,leftHigh⟩
  · exact escape
  by_contra trapped
  obtain ⟨west,east⟩ := ObtuseCornerLaunchEscape.trapped_lower_span_strictly_covers_far_projections_any_upper_span
    ms 0 1 2 3 (by norm_num) qPos (by linarith only [qLow]) yPos under gap left right index_values
    geo.left geo.right geo.near geo.far (disjoint 0 3 (by decide)) (disjoint 1 3 (by decide)) trapped
  have westBound : ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim (-9) 1 K x y≤ -7 := by
    have quotient : (K-1)*(x-(-9)*y)/(K-y)≤2 := by
      apply (div_le_iff₀ denom).mpr
      linarith only [heightBound]
    unfold ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim
    linarith only [quotient]
  have eastBound : (-27/10:ℝ)≤ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim q 1 K x y := by
    have quotient : (-3:ℝ)≤(K-1)*(x-q*y)/(K-y) := by
      apply (le_div_iff₀ denom).mpr
      have low : (-3:ℝ)≤x-q*y := by linarith only [xLo,yHi,qyBound]
      have bound := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr gap.le)
      linarith only [bound,under]
    unfold ObtuseCornerLaunchEscape.lowerCrossingOfSupportAim
    linarith only [quotient,qLow]
  exact trapped (escape_with_coverage geo qLow qHigh right ⟨xLo,xHi⟩ ⟨yLo,yHi⟩ leftLow leftHigh
    (west.le.trans westBound) (eastBound.trans east.le))

/-- The reference right tilt is included throughout the rectangle. -/
theorem escape_for_rectangle_at_close_heights {ms : Fin 4 → Mirror} {K x y : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (heightBound : (K-1)*(x+9*y-2)≤2*(1-y))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ :=
  escape_for_rectangle_with_right_tilt geo le_rfl (by linarith only [xBounds.2,yBounds.1])
    xBounds yBounds heightBound disjoint

/-- A single height bound works throughout the whole source rectangle. -/
theorem escape_for_rectangle_with_uniform_tilt_and_height {ms : Fin 4 → Mirror} {q K x y : ℝ}
    (geo : Layout ms (-9) q 1 K) (qLow : (61/10:ℝ)≤q) (qHigh : q≤8) (small : K≤1+2/1261)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  have right : x<q*y := by
    have yNonneg : 0≤y := by linarith only [yBounds.1]
    have scaled := mul_le_mul_of_nonneg_right qLow yNonneg
    linarith only [scaled,xBounds.2,yBounds.1]
  apply escape_for_rectangle_with_right_tilt geo qHigh right xBounds yBounds _ disjoint
  have upper : x+9*y-2≤(1261/100:ℝ) := by linarith only [xBounds.2,yBounds.2]
  have scaled := mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr geo.heights.le)
  linarith only [scaled,small,yBounds.2]

theorem escape_for_rectangle_with_uniform_height_bound {ms : Fin 4 → Mirror} {K x y : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+2/1261)
    (xBounds : x∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ :=
  escape_for_rectangle_with_uniform_tilt_and_height geo (by norm_num) le_rfl small xBounds yBounds disjoint

/-- The uniform tilted family in the original length units, with the
lower horizontal support at any positive height above the apex. -/
theorem escape_for_rectangle_at_physical_scale {ms : Fin 4 → Mirror} {q H K x y : ℝ}
    (geo : Layout ms (-9) q H K) (pos : 0<H)
    (qLow : (61/10:ℝ)≤q) (qHigh : q≤8) (small : K≤(1+2/1261)*H)
    (xBounds : x/H∈Set.Icc (53/10:ℝ) (57/10)) (yBounds : y/H∈Set.Icc (19/20:ℝ) (99/100))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  let frame := AdaptiveApex.normalizationFrame H pos
  let scene (i : Fin 4) := frame.mirror (ms i)
  have point (z : Point) : frame.point z=(z.1/H,z.2/H) := AdaptiveApex.normalized_point H pos z
  have tilted {m : Mirror} {p : ℝ} (line : side m p 0) : side (frame.mirror m) p 0 := by
    change (frame.point m.startPoint).1=p*(frame.point m.startPoint).2+0 ∧
      (frame.point m.endPoint).1=p*(frame.point m.endPoint).2+0
    rw [point,point]
    constructor
    · dsimp only
      rw [line.1,add_zero,mul_div_assoc,add_zero]
    · dsimp only
      rw [line.2,add_zero,mul_div_assoc,add_zero]
  have horizontal {m : Mirror} {h : ℝ} (line : base m h) : base (frame.mirror m) (h/H) := by
    change (frame.point m.startPoint).2=h/H ∧ (frame.point m.endPoint).2=h/H
    rw [point,point]
    exact ⟨congrArg (fun z : ℝ => z/H) line.1,congrArg (fun z : ℝ => z/H) line.2⟩
  have near : base (scene 2) 1 := by simpa [scene,pos.ne'] using horizontal geo.near
  have mapped : Layout scene (-9) q 1 (K/H) :=
    ⟨tilted geo.left,tilted geo.right,near,horizontal geo.far,(lt_div_iff₀ pos).mpr
      (by simpa using geo.heights)⟩
  have apart (i j : Fin 4) (distinct : i≠j) : Disjoint (scene i).closedSegment (scene j).closedSegment :=
    (MirrorFrame.map_disjoint frame (ms i) (ms j)).mpr (disjoint i j distinct)
  obtain ⟨w,moving,escape⟩ := escape_for_rectangle_with_uniform_tilt_and_height mapped qLow qHigh
    ((div_le_iff₀ pos).mpr small) xBounds yBounds apart
  obtain ⟨v,velocity⟩ := MirrorFrame.vector_surj frame w
  refine ⟨v,(MirrorFrame.vector_ne_zero_iff frame v).mp (by rwa [velocity]),?_⟩
  apply (MirrorTipFrame.map_tip_escape_iff frame ms ⟨(x,y),v⟩).mp
  have mappedRay : frame.ray ⟨(x,y),v⟩=(⟨(x/H,y/H),w⟩ : Ray) := by
    change (⟨frame.point (x,y),frame.vector v⟩ : Ray)=_
    rw [point,velocity]
  rwa [mappedRay]

#print axioms SourceBox.required_bounce_sound
#print axioms escape_for_rectangle_at_close_heights
#print axioms escape_for_rectangle_with_uniform_height_bound
#print axioms escape_for_rectangle_with_right_tilt
#print axioms escape_for_rectangle_with_uniform_tilt_and_height
#print axioms escape_for_rectangle_at_physical_scale

end OMA.S_mo_286155.ObtuseSourceRectangleAllSpans
