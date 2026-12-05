import FixedApexSample
import BoxRotationChecks
import OrientedApexTrace

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart ObtuseRotationChecks
open MirrorAffineBounds (Box)
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexChart (Wall)

def boxOrigin (box : Box) : PointRange :=
  (DyadicRange.enclose ⟨box.xmin,box.xmax⟩,DyadicRange.enclose ⟨box.ymin,box.ymax⟩)

def boxScene (box : Box) (p : DyadicRange) (matrix : PointRange) : SceneRanges :=
  ⟨p,matrix,(DyadicRange.lit box.xmax).add (p.mul (.lit (1-box.ymax))),.lit box.xmin⟩

def orientedBoxCheck (box : Box) (qmax : ℚ) (input : Range) (pairs : ℕ) (nearFirst : Bool) : Bool :=
  let p := DyadicRange.enclose input
  match coefficients p with
  | none => false
  | some c =>
    let config := boxScene box p c
    let aimList := targets c pairs
    let origin := boxOrigin box
    nonzero (sub aimList.1.1 origin.1) &&
      if nearFirst then orientedTraceInitialNear config qmax origin aimList.1 aimList.2
      else orientedTrace config qmax origin aimList.1 aimList.2

theorem box_fan_of_oriented_check {ms : Fin 4 → Mirror} {k q K x y : ℝ} {qmax : ℚ}
    {r : Range} {box : Box} {pairs : ℕ} {nearFirst : Bool}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (yPos : 0<y) (belowNear : y<1)
    (left : (-k)*y<x) (right : x<q*y) (qUpper : q≤qmax) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : r.holds (-k)) (within : box.contains x y)
    (tested : orientedBoxCheck box qmax r pairs nearFirst=true) :
    EscapeFan ms (x,y) := by
  cases hc : coefficients (DyadicRange.enclose r) with
  | none => simp [orientedBoxCheck,hc] at tested
  | some c =>
    let config := boxScene box (DyadicRange.enclose r) c
    let aimList := targets c pairs
    let old := Aff.lit (.lit 0)
    let f : Chart := ⟨Aff.x,Aff.y,if nearFirst then reflectTarget .near (aim pairs) else aim pairs⟩
    have recorded : (nonzero (sub aimList.1.1 (boxOrigin box).1) &&
        (if nearFirst then orientedTraceInitialNear config qmax (boxOrigin box) aimList.1 aimList.2
         else orientedTrace config qmax (boxOrigin box) aimList.1 aimList.2))=true := by
      simpa [orientedBoxCheck,hc,config,aimList] using tested
    obtain ⟨axisOk,bounces⟩ := (Bool.and_eq_true _ _).mp recorded
    have interval := DyadicRange.enclose_holds tilt
    have matrix := coefficients_sound interval hc
    have target := target_sound matrix pairs
    have low : x+(1-y)*(-k)≤(boxSpan box).low.eval (-k) := by
      have t := mul_le_mul_of_nonpos_right
        (sub_le_sub_left within.2.2.2 1) (neg_nonpos.mpr kPos.le)
      simpa only [boxSpan,Expr.eval,Rat.cast_sub,Rat.cast_one] using add_le_add within.2.1 t
    have high : (boxSpan box).high.eval (-k)≤x := within.1
    have loBound : config.lower.holds ((boxSpan box).low.eval (-k)) := by
      have sum := DyadicRange.add_holds (lit_sound box.xmax)
        (DyadicRange.mul_holds interval (lit_sound (1-box.ymax)))
      simpa [config,boxScene,boxSpan,Expr.eval,mul_comm] using sum
    have hiBound : config.upper.holds ((boxSpan box).high.eval (-k)) := lit_sound box.xmin
    have source : f.origin (-k) x y=(x,y) := by simp [f,Chart.origin]
    have absSource : pointBound (boxOrigin box) (x,y) :=
      ⟨DyadicRange.enclose_holds ⟨within.1,within.2.1⟩,
        DyadicRange.enclose_holds ⟨within.2.2.1,within.2.2.2⟩⟩
    have absOrigin : pointBound (boxOrigin box) (f.origin (-k) x y) := source.symm ▸ absSource
    have axis : (f.direction (-k) x y).1≠0 := by
      have launch := nonzero_sound (sub_sound target.1 absSource.1) axisOk
      unfold Chart.direction
      rw [source]
      cases nearFirst <;> simpa [targetValue,f,reflectTarget] using launch
    have oldZero : old.value (-k) x y=0 := by norm_num [old,Expr.eval]
    apply fan_of_chart_route geo kPos yPos belowNear left right wide low high apex disjoint source axis
    intro region inside pStrict qStrict below
    cases nearFirst with
    | false =>
      have trajectory : TraceSigns (boxSpan box) qmax (-k) x y pairs Aff.x Aff.y old :=
        oriented_trace_sound interval matrix loBound hiBound absOrigin
          (by simpa [aimList,config,boxScene] using bounces)
      exact oldZero ▸ apexRoute_of_traceSigns region qUpper (by rw [oldZero]) trajectory
        (oldZero.symm ▸ inside) (oldZero.symm ▸ pStrict) (oldZero.symm ▸ qStrict)
    | true =>
      have trajectory : InitialNearSigns (boxSpan box) qmax (-k) x y pairs Aff.x Aff.y old :=
        oriented_trace_initial_near_sound interval matrix loBound hiBound absOrigin
          (by simpa [aimList,config,boxScene] using bounces)
      exact oldZero ▸ apexRoute_of_initialNearSigns region qUpper (by rw [oldZero]) trajectory
        (oldZero.symm ▸ inside) (oldZero.symm ▸ qStrict) (oldZero.symm ▸ below)

inductive BoxCover (box : Box) (qmax : ℚ) : ℚ → ℚ → Prop
  | strip {lo hi : ℚ} {pairs : ℕ} {nearFirst : Bool}
      (checked : orientedBoxCheck box qmax ⟨-hi,-lo⟩ pairs nearFirst=true) :
      BoxCover box qmax lo hi
  | join {lo mid hi : ℚ} : BoxCover box qmax lo mid → BoxCover box qmax mid hi →
      BoxCover box qmax lo hi

theorem BoxCover.checked {box : Box} {qmax lo hi : ℚ} {k : ℝ}
    (cover : BoxCover box qmax lo hi) (lower : (lo:ℝ)≤k) (upper : k≤hi) :
    ∃ r pairs nearFirst, r.holds (-k) ∧ orientedBoxCheck box qmax r pairs nearFirst=true := by
  induction cover with
  | @strip a b pairs nearFirst proof =>
    refine ⟨⟨-b,-a⟩,pairs,nearFirst,?_,proof⟩
    simpa [Range.holds] using (And.intro (neg_le_neg upper) (neg_le_neg lower))
  | @join a mid b _ _ left right =>
    rcases le_total k (mid:ℝ) with h | h
    · exact left lower h
    · exact right h upper

def centerBox : Box := ⟨1/50,1/10,47/100,53/100⟩

/-- A certificate for moderate left slopes, combined with the analytic
    large-slope theorem, covers this box at every left slope. -/
theorem escape_in_scaled_center_box_of_cover
    (certified : BoxCover centerBox 1 1 35)
    {ms : Fin 4 → Mirror} {k q H K x y : ℝ} (geo : Layout ms (-k) q H K)
    (heightPos : 0<H) (kPos : 0<k) (qUpper : q≤1) (wide : 1≤k*q)
    (within : centerBox.contains (x/H) (y/H)) (right : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  have xMin := (le_div_iff₀ heightPos).mp
    (show (1/50:ℝ)≤x/H by simpa [centerBox] using within.1)
  have xMax := (div_le_iff₀ heightPos).mp
    (show x/H≤(1/10:ℝ) by simpa [centerBox] using within.2.1)
  have yMin := (le_div_iff₀ heightPos).mp
    (show (47/100:ℝ)≤y/H by simpa [centerBox] using within.2.2.1)
  have yMax := (div_le_iff₀ heightPos).mp
    (show y/H≤(53/100:ℝ) by simpa [centerBox] using within.2.2.2)
  have xPos : 0<x := (mul_pos (by norm_num) heightPos).trans_le xMin
  have yPos : 0<y := (mul_pos (by norm_num) heightPos).trans_le yMin
  have below : y<H := by linarith only [yMax,heightPos]
  have left : (-k)*y<x := (mul_neg_of_neg_of_pos (neg_lt_zero.mpr kPos) yPos).trans xPos
  by_cases large : 35≤k
  · have qPos : 0<q := pos_of_mul_pos_right (zero_lt_one.trans_le wide) kPos.le
    have obtuse : 1+(-k)*q≤0 := by linarith only [wide]
    have leftLimit : x+k*y≤H*nearRadiusFloor k (x/H) := by
      rw [nearRadiusFloor,if_pos (div_nonneg xPos.le heightPos.le)]
      have enough : (1/10:ℝ)+k*(53/100)≤2*k/3+2/3 := by linarith only [kPos]
      calc
        _ ≤ (1/10:ℝ)*H + k*((53/100:ℝ)*H) :=
          add_le_add xMax (mul_le_mul_of_nonneg_left yMax kPos.le)
        _ = H*((1/10:ℝ)+k*(53/100)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left enough heightPos.le
    have rightLimit : -H/3≤x+q*(H-y) :=
      (by linarith only [heightPos] : -H/3≤0).trans
        (add_nonneg xPos.le (mul_nonneg qPos.le (sub_nonneg.mpr below.le)))
    exact common_escape_interval_large_tilt_any_far_height geo heightPos large qPos qUpper obtuse
      yPos below left right apex disjoint leftLimit rightLimit
  · have kLower : 1≤k := by
      simpa only [mul_one] using wide.trans (mul_le_mul_of_nonneg_left qUpper kPos.le)
    obtain ⟨r,pairs,nearFirst,tilt,checked⟩ := certified.checked
      (by simpa using kLower) (by simpa using le_of_not_ge large)
    apply common_escape_interval_of_fan (source_outside_layout geo left right below) disjoint
    apply open_fan_scaled_of_normalized geo heightPos left right apex disjoint
    intro scene mapped l rgt corner separate
    exact box_fan_of_oriented_check (pairs := pairs) (nearFirst := nearFirst) mapped kPos
      (div_pos yPos heightPos) ((div_lt_one heightPos).mpr below)
      l rgt (by simpa using qUpper) wide corner separate tilt within checked

#print axioms box_fan_of_oriented_check

end OMA.S_mo_286155.FixedApex
