import ObtuseMixedCapAim
import ObtuseLowerCornerAngularInterval

namespace OMA.S_mo_286155.ObtuseMixedCapBand

open TrapezoidBase ObtuseWedgePhase MirrorTipConventions MirrorInteriorLeg
open MirrorEndpointEvents
open ObtuseDirectTipAim (side_at_closed_point level_at_closed_point)
open ReflectingPolynomialCertificate
open ObtuseLowerCornerAngularInterval (range_fits_of_endpoint_bounds)

def upperHeight : Linear := ⟨1,1/1000000⟩

def ranges (leftFloor : ℚ) (rightFloor : Option ℚ) (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-9),⟨none,none⟩,some (.const leftFloor,.const (4/5))⟩
  | 1 => ⟨.tilt 8,⟨rightFloor.map Linear.const,none⟩,none⟩
  | 2 => ⟨.flat (.const 1),⟨some (.const (-689/100)),none⟩,
      some (.const (-681/100),.const (-14/5))⟩
  | _ => ⟨.flat upperHeight,⟨none,none⟩,none⟩

def lowerSlope : ℚ := 143939/1000000
def upperSlope : ℚ := 143942/1000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked :
    SourceBox.checkTo (ranges (-1/100) (some (1/1000))) (SourceBox.eastwardDeparture (-9) 8) 25
      (DirectionInterval.launch (686/125) (49/50) (-1) lowerSlope upperSlope)=true := by
  decide +kernel

def heightCoordinate (K : ℝ) : ℝ := (K-1)*1000000

theorem height_eq (K : ℝ) : upperHeight.at (heightCoordinate K)=K := by
  norm_num [upperHeight,Linear.at,heightCoordinate]
  ring

structure LowerExtent (ms : Fin 4 → Mirror) : Prop where
  lowerFloor : (-689/100:ℝ)≤min (ms 2).startPoint.1 (ms 2).endPoint.1
  lowerLow : min (ms 2).startPoint.1 (ms 2).endPoint.1≤ -681/100
  lowerHigh : (-14/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1

private theorem fits_of_extents {ms : Fin 4 → Mirror} {K u : ℝ}
    {leftFloor : ℚ} {rightFloor : Option ℚ}
    (geo : Layout ms (-9) 8 1 K) (height : upperHeight.at u=K)
    (leftLow : min (ms 0).startPoint.2 (ms 0).endPoint.2≤(leftFloor:ℝ))
    (leftHigh : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (rightLow : ∀ f, rightFloor=some f → (f:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (extents : LowerExtent ms) (i : Fin 4) :
    (ranges leftFloor rightFloor i).Fits u (ms i) := by
  apply range_fits_of_endpoint_bounds
  · rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Support.fits] using geo.left
    · simpa [ranges,Support.fits] using geo.right
    · simpa [ranges,Support.fits,Linear.const,Linear.at] using geo.near
    · simpa [ranges,Support.fits,height] using geo.far
  · rcases index_values i with rfl | rfl | rfl | rfl
    all_goals simp [ranges,Bounds.holds,Support.coordReal,Linear.const,Linear.at]
    · cases h : rightFloor with
      | none => simp
      | some f =>
        have floor := rightLow f h
        simpa [h,Linear.const,Linear.at] using And.intro floor (floor.trans min_le_max)
    · simpa [Rat.cast_div,neg_div] using
        And.intro extents.lowerFloor (extents.lowerFloor.trans min_le_max)
  · intro lo hi tag
    rcases index_values i with rfl | rfl | rfl | rfl
    all_goals simp [ranges] at tag
    all_goals obtain ⟨rfl,rfl⟩ := tag
    all_goals simp [ranges,Support.coordReal,Linear.const,Linear.at,Rat.cast_div,neg_div]
    · simpa using And.intro leftLow leftHigh
    · simpa [neg_div] using And.intro extents.lowerLow extents.lowerHigh

theorem height_coordinate_bounds {K : ℝ} (high : 1<K) (small : K≤1+1/1000000) :
    0<heightCoordinate K ∧ heightCoordinate K≤1 := by
  unfold heightCoordinate
  constructor <;> linarith only [high,small]

/-- One fixed interval of launches escapes throughout the range of close
horizontal heights. The left and upper mirrors may extend arbitrarily
beyond their required ranges. -/
theorem escapes_on_mixed_cap_band {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (leftLow : min (ms 0).startPoint.2 (ms 0).endPoint.2≤ -1/100)
    (leftHigh : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (rightLow : (1/1000:ℝ)≤min (ms 1).startPoint.2 (ms 1).endPoint.2)
    (extents : LowerExtent ms) (s : ℝ)
    (lower : (lowerSlope:ℝ)≤s) (upper : s≤(upperSlope:ℝ)) :
    EscapesWithReflectingTips ms ⟨(686/125,49/50),(-1,-s)⟩ := by
  let w := (s-(lowerSlope:ℝ))/((upperSlope:ℝ)-(lowerSlope:ℝ))
  have width : 0<(upperSlope:ℝ)-(lowerSlope:ℝ) := by norm_num [lowerSlope,upperSlope]
  obtain ⟨uPos,uLe⟩ := height_coordinate_bounds geo.heights small
  let p : SourceBox.Parameter :=
    ⟨heightCoordinate K,w,0,uPos,uLe,
      ⟨div_nonneg (sub_nonneg.mpr lower) width.le,
        (div_le_one width).mpr (sub_le_sub_right upper _)⟩,by constructor <;> norm_num⟩
  have slope : SourceBox.mix p.x (lowerSlope:ℝ) (upperSlope:ℝ)=s := by
    have scaled := div_mul_cancel₀ (s-(lowerSlope:ℝ)) width.ne'
    change SourceBox.mix w (lowerSlope:ℝ) (upperSlope:ℝ)=s
    unfold SourceBox.mix
    change w*((upperSlope:ℝ)-(lowerSlope:ℝ))=_ at scaled
    linarith only [scaled]
  let start := DirectionInterval.launch (686/125) (49/50) (-1) lowerSlope upperSlope
  have terminal (r : SourceBox.BoxRay) (h : SourceBox.valid p r)
      (outward : SourceBox.eastwardDeparture (-9) 8 r=true) :
      EscapesWithReflectingTips ms (SourceBox.rayAt p r) := by
    obtain ⟨left,right,up,fast⟩ := SourceBox.eastward_departure_sound p h outward
    exact (ObtuseUpperLeftDeparture.both_escape_from_closed_east_side geo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using left) (by simpa using right) up (by simpa using fast)).1
  have fit := fits_of_extents (leftFloor := -1/100) (rightFloor := some (1/1000))
    geo (height_eq K) (by simpa [neg_div,one_div] using leftLow) leftHigh
    (fun f eq => by simpa [←Option.some.inj eq,one_div] using rightLow) extents
  have escaped := SourceBox.checkTo_sound p Function.surjective_id fit terminal
    (DirectionInterval.launch_valid p (686/125) (49/50) (-1) lowerSlope upperSlope) checked
  have launchEq : SourceBox.rayAt p start=⟨(686/125,49/50),(-1,-s)⟩ := by
    have origin := DirectionInterval.launch_origin p (686/125) (49/50) (-1) lowerSlope upperSlope
    have velocity := DirectionInterval.launch_direction p (686/125) (49/50) (-1) lowerSlope upperSlope
    rw [slope] at velocity
    change (SourceBox.rayAt p start).origin=_ at origin
    change (SourceBox.rayAt p start).direction=_ at velocity
    cases e : SourceBox.rayAt p start
    exact congrArg₂ Ray.mk (by simpa [e] using origin) (by simpa [e] using velocity)
  rw [←launchEq]
  exact escaped

def alternatingLaunch (caps : List (Fin 4)) : SourceBox.BoxRay :=
  let low := ObtuseMixedCapAim.alternatingTarget 1 caps
  let high := ObtuseMixedCapAim.alternatingTarget ObtuseMixedCapAim.mixedHeight caps
  let dx : Linear := ⟨low.1-686/125,high.1-low.1⟩
  let dy : Linear := ⟨low.2-49/50,high.2-low.2⟩
  fun _ => ⟨⟨(Linear.const (686/125)).quad,(Linear.const (49/50)).quad,.const 1⟩,
    (dx,dy),((dy.scale (686/125)).sub (dx.scale (49/50))).quad⟩

theorem alternating_launch_origin (p : SourceBox.Parameter) (caps : List (Fin 4)) :
    (SourceBox.rayAt p (alternatingLaunch caps)).origin=(686/125,49/50) := by
  norm_num [SourceBox.rayAt,SourceBox.pointAt,SourceBox.lin,SourceBox.quad,alternatingLaunch,
    Linear.const,Linear.quad,Linear.at,Quadratic.at]

theorem alternating_launch_valid (p : SourceBox.Parameter) (caps : List (Fin 4)) :
    SourceBox.valid p (alternatingLaunch caps) := by
  constructor
  · norm_num [SourceBox.lin,alternatingLaunch,Linear.const,Linear.at]
  · rw [alternating_launch_origin]
    simp [SourceBox.quad,SourceBox.lin,SourceBox.rayAt,alternatingLaunch,
      Linear.sub,Linear.add,Linear.scale,Linear.quad,Linear.at,Quadratic.at,
      angular,ObtuseLowerGapMap.moment]
    ring

private def apexLaunch : SourceBox.BoxRay := alternatingLaunch ObtuseMixedCapAim.mixedCaps

private def apexSpan : Option (Linear × Linear) := some (.const 0,.const (4/5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem apex_checked :
    SourceBox.checkTo (ranges 0 none) (SourceBox.apexDeparture (-9) 8 1 apexSpan) 24 apexLaunch=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem apex_launch_moving : SourceBox.moves apexLaunch=true := by decide +kernel

theorem first_at_apex_of_lower_clear {ms : Fin 4 → Mirror} {q K t : ℝ} {r : Ray}
    (geo : Layout ms (-9) q 1 K) (contact : ClosedContact r (ms 0) t)
    (endpoint : advance r.origin r.direction t=(0,0))
    (west : sideValue q r.origin<0) (below : r.origin.2≤K) (down : r.direction.2<0)
    (clearLower : ∀ s, ¬ClosedContact r (ms 2) s) :
    ClosedFirst ms r 0 t := by
  have atRight : sideValue q r.origin+t*sideValue q r.direction=0 := by
    rw [←sideValue_advance,endpoint]
    simp [sideValue]
  have rightRate : 0<sideValue q r.direction := by
    have positive : 0<t*sideValue q r.direction := by linarith only [west,atRight]
    exact pos_of_mul_pos_right positive contact.1.le
  refine ⟨contact,?_⟩
  intro i s early other
  have under : (advance r.origin r.direction s).2<K := by
    change r.origin.2+s*r.direction.2<K
    linarith only [below,mul_neg_of_pos_of_neg other.1 down]
  rcases index_values i with rfl | rfl | rfl | rfl
  · exact early.ne (closed_contact_time_unique other contact)
  · have rightLine := side_at_closed_point geo.right other.2.1
    rw [sideValue_advance] at rightLine
    linarith only [rightLine,atRight,mul_lt_mul_of_pos_right early rightRate]
  · exact clearLower s other
  · exact under.ne (level_at_closed_point geo.far other.2.1)

/-- For every upper height within one millionth of the lower mirror,
the adaptive mixed route escapes for arbitrary right-mirror extents. -/
theorem adaptive_escape_in_mixed_cap_band {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (leftLow : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0)
    (leftHigh : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (extents : LowerExtent ms) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(686/125,49/50),v⟩ := by
  obtain ⟨uPos,uLe⟩ := height_coordinate_bounds geo.heights small
  let p : SourceBox.Parameter :=
    ⟨heightCoordinate K,0,0,uPos,uLe,by constructor <;> norm_num,by constructor <;> norm_num⟩
  have fit := fits_of_extents (leftFloor := 0) (rightFloor := none)
    geo (height_eq K) (by simpa using leftLow) leftHigh (by simp) extents
  have terminal (r : SourceBox.BoxRay) (good : SourceBox.valid p r)
      (aim : SourceBox.apexDeparture (-9) 8 1 apexSpan r=true) :
      EscapesWithReflectingTips ms (SourceBox.rayAt p r) := by
    obtain ⟨t,hit,endpoint,west,below,down,left,east,up,fast⟩ :=
      SourceBox.apex_departure_sound p (show
        ((⟨.tilt (-9),⟨none,none⟩,apexSpan⟩ : ContactRange)).Fits p.u (ms 0) from fit 0) good aim
    have low : (SourceBox.rayAt p r).origin.2≤1 := by simpa using below
    have first := first_at_apex_of_lower_clear geo hit endpoint
      (by simpa using west) (low.trans geo.heights.le) down (by
        intro s contact
        have level := level_at_closed_point geo.near contact.2.1
        change (SourceBox.rayAt p r).origin.2+s*(SourceBox.rayAt p r).direction.2=1 at level
        linarith only [low,level,mul_neg_of_pos_of_neg contact.1 down])
    have escapes := ObtuseUpperLeftDeparture.both_escape_from_closed_east_side geo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using left) (by simpa using east) up (by simpa using fast)
    exact ObtuseCapTipHandoff.prepend_closed_prefix (.hit first (.nil _)) escapes.1
  have escaped := SourceBox.checkTo_sound p Function.surjective_id fit terminal
    (alternating_launch_valid p ObtuseMixedCapAim.mixedCaps) apex_checked
  change EscapesWithReflectingTips ms (SourceBox.rayAt p apexLaunch) at escaped
  have moving := SourceBox.moves_at p apex_launch_moving
  have origin := alternating_launch_origin p ObtuseMixedCapAim.mixedCaps
  change (SourceBox.rayAt p apexLaunch).origin=_ at origin
  cases e : SourceBox.rayAt p apexLaunch with
  | mk o v =>
    have point : o=(686/125,49/50) := by simpa [e] using origin
    subst o
    exact ⟨v,by simpa [e] using moving,by simpa [e] using escaped⟩

theorem escape_or_left_coverage_of_tilts {ms : Fin 4 → Mirror} {k q K x y top : ℝ}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (qLow : 1≤q) (xNonneg : 0≤x)
    (west : (-k)*y<x) (east : x<q*y) (under : y<1) (margin : (q*q-1)*y≤2*q*x)
    (topPos : 0<top) (topBelow : top<y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    (∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) ∨
      min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 ∧
        top≤max (ms 0).startPoint.2 (ms 0).endPoint.2 := by
  have outside (i : Fin 4) : (x,y)∉(ms i).closedSegment := by
    intro hit
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (sub_pos.mpr west).ne' (side_at_closed_point geo.left hit)
    · exact (sub_neg.mpr east).ne (side_at_closed_point geo.right hit)
    · exact under.ne (level_at_closed_point geo.near hit)
    · exact (under.trans geo.heights).ne (level_at_closed_point geo.far hit)
  by_cases gap : ∃ z : ℝ, 0<z ∧ z≤top ∧ ((-k)*z,z)∉(ms 0).closedSegment
  · obtain ⟨z,positive,low,missing⟩ := gap
    obtain ⟨s,δ,δPos,around⟩ := ObtuseDeepShortLeft.common_interval_of_missing_left_any_right
      geo kPos qLow xNonneg west east under positive (low.trans_lt topBelow)
      margin outside disjoint missing
    exact .inl ⟨(-1,-s),by simp,(around s (by simpa using δPos)).1⟩
  have covered (z : ℝ) (positive : 0<z) (low : z≤top) :
      ((-k)*z,z)∈(ms 0).closedSegment := by
    by_contra missing
    exact gap ⟨z,positive,low,missing⟩
  have tall := (ObtuseApexEscapeFan.height_range (covered top topPos le_rfl)).2
  have low : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 := by
    by_contra! positive
    let z := min (min (ms 0).startPoint.2 (ms 0).endPoint.2 / 2) top
    have zPos : 0<z := lt_min (half_pos positive) topPos
    have zLow : z≤top := min_le_right _ _
    have inside := (ObtuseApexEscapeFan.height_range (covered z zPos zLow)).1
    exact (lt_irrefl _) (inside.trans_lt ((min_le_left _ _).trans_lt (half_lt_self positive)))
  exact .inr ⟨low,tall⟩

theorem escape_or_left_coverage_of_right_tilt {ms : Fin 4 → Mirror} {q K x y top : ℝ}
    (geo : Layout ms (-9) q 1 K) (qLow : 1≤q) (xNonneg : 0≤x)
    (west : (-9)*y<x) (east : x<q*y) (under : y<1) (margin : (q*q-1)*y≤2*q*x)
    (topPos : 0<top) (topBelow : top<y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    (∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) ∨
      min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 ∧
        top≤max (ms 0).startPoint.2 (ms 0).endPoint.2 :=
  escape_or_left_coverage_of_tilts geo (by norm_num) qLow xNonneg west east under margin
    topPos topBelow disjoint

theorem escape_or_left_coverage_from {ms : Fin 4 → Mirror} {K x y top : ℝ}
    (geo : Layout ms (-9) 8 1 K) (xNonneg : 0≤x)
    (west : (-9)*y<x) (east : x<8*y) (under : y<1) (margin : ((8:ℝ)*8-1)*y≤2*8*x)
    (topPos : 0<top) (topBelow : top<y)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    (∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) ∨
      min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 ∧
        top≤max (ms 0).startPoint.2 (ms 0).endPoint.2 :=
  escape_or_left_coverage_of_right_tilt geo (by norm_num) xNonneg west east under margin
    topPos topBelow disjoint

theorem escape_or_left_coverage {ms : Fin 4 → Mirror} {K top : ℝ}
    (geo : Layout ms (-9) 8 1 K) (topPos : 0<top) (topBelow : top<49/50)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    (∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(686/125,49/50),v⟩) ∨
      min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 ∧
        top≤max (ms 0).startPoint.2 (ms 0).endPoint.2 :=
  escape_or_left_coverage_from geo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) topPos topBelow disjoint

/-- With the stated lower span and close heights, escape holds for
arbitrary spans on each of the other three supports. -/
theorem escape_with_arbitrary_other_spans {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (extents : LowerExtent ms)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(686/125,49/50),v⟩ := by
  rcases escape_or_left_coverage (top := 4/5) geo (by norm_num) (by norm_num) disjoint
    with escapes | ⟨low,tall⟩
  · exact escapes
  · exact adaptive_escape_in_mixed_cap_band geo small low tall extents

#print axioms SourceBox.eastward_departure_sound
#print axioms SourceBox.apex_departure_sound
#print axioms escapes_on_mixed_cap_band
#print axioms adaptive_escape_in_mixed_cap_band
#print axioms escape_with_arbitrary_other_spans

end OMA.S_mo_286155.ObtuseMixedCapBand
