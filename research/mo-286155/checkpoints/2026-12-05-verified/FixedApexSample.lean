import FixedApexTrace
import HybridRotationChecks

namespace OMA.S_mo_286155.FixedApex

open MirrorSlopeArithmetic ParametricApexChart ObtuseRotationChecks
open MirrorInteriorLeg MirrorTipConventions MirrorEndpointPerturbation AdaptiveApex
open ObtuseApexChart (Wall)

def sampleScene (r : DyadicRange) (c : PointRange) : SceneRanges :=
  ⟨r,c,(DyadicRange.lit sourceX).add (r.mul (.lit (1/2))),.lit sourceX⟩

def sampleOrigin : PointRange := (.lit sourceX,.lit sourceY)

def sampleCheck (qmax : ℚ) (input : Range) (pairs : ℕ) (nearFirst : Bool) : Bool :=
  let r := DyadicRange.enclose input
  match coefficients r with
  | none => false
  | some c =>
    let config := sampleScene r c
    let aimList := targets c pairs
    let old := DyadicRange.lit 0
    nonzero (sub aimList.1.1 (DyadicRange.lit sourceX)) &&
      if nearFirst then traceInitialNear config qmax sampleOrigin aimList.1 old aimList.2
      else trace config qmax sampleOrigin aimList.1 old aimList.2

theorem sample_fan_of_fixed_check {ms : Fin 4 → Mirror} {k q K : ℝ} {qmax : ℚ}
    {r : Range} {pairs : ℕ} {nearFirst : Bool}
    (geo : Layout ms (-k) q 1 K) (kPos : 0<k) (right : (3/50:ℝ)<q*(1/2))
    (qUpper : q≤qmax) (wide : 1≤k*q)
    (apex : (0,0)∈(ms 0).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (tilt : r.holds (-k)) (tested : sampleCheck qmax r pairs nearFirst=true) :
    EscapeFan ms (3/50,1/2) := by
  cases hc : coefficients (DyadicRange.enclose r) with
  | none => simp [sampleCheck,hc] at tested
  | some c =>
    let config := sampleScene (DyadicRange.enclose r) c
    let aimList := targets c pairs
    let ox := Aff.lit (.lit sourceX)
    let oy := Aff.lit (.lit sourceY)
    let old := Aff.lit (.lit 0)
    let f : Chart := ⟨ox,oy,if nearFirst then reflectTarget .near (aim pairs) else aim pairs⟩
    have recorded : (nonzero (sub aimList.1.1 (DyadicRange.lit sourceX)) &&
        (if nearFirst then traceInitialNear config qmax sampleOrigin aimList.1 (.lit 0) aimList.2
         else trace config qmax sampleOrigin aimList.1 (.lit 0) aimList.2))=true := by
      simpa [sampleCheck,hc,config,aimList] using tested
    obtain ⟨axisOk,bounces⟩ := (Bool.and_eq_true _ _).mp recorded
    have interval := DyadicRange.enclose_holds tilt
    have matrix := coefficients_sound interval hc
    have target := target_sound matrix pairs
    have leftEdge : (-k)*(1/2:ℝ)<3/50 := by nlinarith only [kPos]
    have loVal : hybridSpan.low.eval (-k)=(3/50:ℝ)-k/2 := by
      norm_num [hybridSpan,nearSpan,sourceX,Expr.eval]
      ring
    have low : (3/50:ℝ)+(1-1/2)*(-k)≤hybridSpan.low.eval (-k) := by
      rw [loVal]
      ring_nf
      exact le_rfl
    have high : hybridSpan.high.eval (-k)≤(3/50:ℝ) := by
      norm_num [hybridSpan,sourceX,Expr.eval]
    have loBound : config.lower.holds (hybridSpan.low.eval (-k)) := by
      rw [loVal]
      have usingBound := DyadicRange.add_holds (lit_sound sourceX) (DyadicRange.mul_holds interval (lit_sound (1/2)))
      simpa [config,sampleScene,sourceX,sub_eq_add_neg,div_eq_mul_inv] using usingBound
    have hiBound : config.upper.holds (hybridSpan.high.eval (-k)) := lit_sound sourceX
    have source : f.origin (-k) (3/50) (1/2)=(3/50,1/2) := by
      norm_num [f,ox,oy,Chart.origin,sourceX,sourceY,Expr.eval]
    have absOrigin : pointBound sampleOrigin (f.origin (-k) (3/50) (1/2)) := by
      rw [source]
      exact ⟨by simpa [sampleOrigin,sourceX] using lit_sound sourceX,
        by simpa [sampleOrigin,sourceY] using lit_sound sourceY⟩
    have axis : (f.direction (-k) (3/50) (1/2)).1≠0 := by
      have launch := nonzero_sound (sub_sound target.1 (lit_sound sourceX)) axisOk
      unfold Chart.direction
      rw [source]
      cases nearFirst <;>
        simpa [targetValue,f,reflectTarget,sourceX] using launch
    have oldZero : old.value (-k) (3/50) (1/2)=0 := by norm_num [old,Expr.eval]
    have initialTime : (DyadicRange.lit 0).holds (old.value (-k) (3/50) (1/2)) := by
      rw [oldZero]
      simpa using lit_sound 0
    apply fan_of_chart_route geo kPos (by norm_num) (by norm_num) leftEdge right wide low high
      apex disjoint source axis
    intro region inside pStrict qStrict below
    cases nearFirst with
    | false =>
      have trajectory : TraceSigns hybridSpan qmax (-k) (3/50) (1/2) pairs ox oy old :=
        trace_sound interval matrix loBound hiBound absOrigin initialTime (by simpa [aimList,config,sampleScene] using bounces)
      exact oldZero ▸ apexRoute_of_traceSigns region qUpper (by rw [oldZero]) trajectory
        (oldZero.symm ▸ inside) (oldZero.symm ▸ pStrict) (oldZero.symm ▸ qStrict)
    | true =>
      have trajectory : InitialNearSigns hybridSpan qmax (-k) (3/50) (1/2) pairs ox oy old :=
        trace_initial_near_sound interval matrix loBound hiBound absOrigin initialTime
          (by simpa [aimList,config,sampleScene] using bounces)
      exact oldZero ▸ apexRoute_of_initialNearSigns region qUpper (by rw [oldZero]) trajectory
        (oldZero.symm ▸ inside) (oldZero.symm ▸ qStrict) (oldZero.symm ▸ below)

inductive Cover (qmax : ℚ) : ℚ → ℚ → Prop
  | strip {lo hi : ℚ} {pairs : ℕ} {nearFirst : Bool}
      (checked : sampleCheck qmax ⟨-hi,-lo⟩ pairs nearFirst=true) : Cover qmax lo hi
  | join {lo mid hi : ℚ} : Cover qmax lo mid → Cover qmax mid hi → Cover qmax lo hi

theorem Cover.checked {qmax lo hi : ℚ} {k : ℝ} (cover : Cover qmax lo hi)
    (lower : (lo:ℝ)≤k) (upper : k≤hi) :
    ∃ r pairs nearFirst, r.holds (-k) ∧ sampleCheck qmax r pairs nearFirst=true := by
  induction cover with
  | @strip a b pairs nearFirst proof =>
    refine ⟨⟨-b,-a⟩,pairs,nearFirst,?_,proof⟩
    simpa [Range.holds] using (And.intro (neg_le_neg upper) (neg_le_neg lower))
  | @join a mid b _ _ left right =>
    rcases le_total k (mid:ℝ) with h | h
    · exact left lower h
    · exact right h upper

#print axioms sample_fan_of_fixed_check

end OMA.S_mo_286155.FixedApex
