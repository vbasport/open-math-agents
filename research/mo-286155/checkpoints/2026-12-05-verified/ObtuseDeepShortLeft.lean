import ObtuseDeepApexLimit
import MirrorBelowExtension
import ObtuseNearApexOutwardFan

namespace OMA.S_mo_286155.ObtuseDeepShortLeft

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg ObtuseDirectTipAim
open ObtuseApexEscapeFan (height_range)
open ObtuseDirectTipEscape (tilted_closed)
open MirrorEndpointEvents MirrorTipConventions MirrorEndpointPerturbation MirrorWordAvoidance MirrorClearPath
open MirrorEscapeStability MirrorBelowExtension ObtuseDeepTraceExample ObtuseDeepApexLimit
open ReflectingBranchCertificate (Face Bounds ContactRange escape_if_every_first_continuation_escapes)
open ObtuseNearApexEscape ObtuseHorizontalFrequency

private theorem lower_extension_order (m : Mirror)
    (enough : (4/5:ℝ)≤max m.startPoint.2 m.endPoint.2) :
    min (min m.startPoint.2 m.endPoint.2) (-1/50) < max m.startPoint.2 m.endPoint.2 :=
  (min_le_right _ _).trans_lt ((by norm_num : (-1/50:ℝ)<4/5).trans_le enough)

noncomputable def lowerExtension (m : Mirror)
    (enough : (4/5:ℝ)≤max m.startPoint.2 m.endPoint.2) : Mirror :=
  let lower := min (min m.startPoint.2 m.endPoint.2) (-1/50)
  let upper := max m.startPoint.2 m.endPoint.2
  ⟨((-9)*lower,lower),((-9)*upper,upper),fun eq => (lower_extension_order m enough).ne (congrArg Prod.snd eq)⟩

theorem member_at_height {m : Mirror} {z : Point} (line : side m (-9) 0)
    (onLine : sideValue (-9) z=0) (after : min m.startPoint.2 m.endPoint.2≤z.2)
    (before : z.2≤max m.startPoint.2 m.endPoint.2) : z∈m.closedSegment := by
  have point := tilted_closed line after before
  have eq : z=((-9)*z.2,z.2) := Prod.ext (sub_eq_zero.mp onLine) rfl
  exact eq.symm ▸ point

/-- The current 25-reflection construction remains sufficient when the left
mirror is required to cover only the heights from zero through four fifths.
The actual mirror may end at the apex. -/
theorem common_interval_with_left_covering_apex {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (fits : ∀ i, i≠0 → i≠3 → (apexRanges i).Fits (ms i))
    (rightAbove : ∀ z∈(ms 1).closedSegment, 0≤z.2)
    (atApex : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0)
    (enough : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ s, HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨source,((apexSlope:ℝ),(apexSlope:ℝ)*v)⟩ ∧
      Escapes ms ⟨source,((apexSlope:ℝ),(apexSlope:ℝ)*v)⟩) := by
  let extended := Function.update ms 0 (lowerExtension (ms 0) enough)
  have same (i : Fin 4) (active : i≠0) : extended i=ms i := Function.update_of_ne active _ _
  have line : side (extended 0) (-9) 0 := by
    simp only [extended,Function.update_self]
    constructor <;> simp [lowerExtension]
  have start : min (extended 0).startPoint.2 (extended 0).endPoint.2 =
      min (min (ms 0).startPoint.2 (ms 0).endPoint.2) (-1/50) := by
    simpa only [extended,Function.update_self,lowerExtension] using min_eq_left (lower_extension_order (ms 0) enough).le
  have finish : max (extended 0).startPoint.2 (extended 0).endPoint.2 = max (ms 0).startPoint.2 (ms 0).endPoint.2 := by
    simpa only [extended,Function.update_self,lowerExtension] using max_eq_right (lower_extension_order (ms 0) enough).le
  have contained : (ms 0).closedSegment ⊆ (extended 0).closedSegment := by
    intro z hit
    have height := height_range hit
    apply member_at_height line (side_at_closed_point geo.left hit)
    · rw [start]
      exact (min_le_left _ _).trans height.1
    · simpa only [finish] using height.2
  have removed (z : Point) (hit : z∈(extended 0).closedSegment) (miss : z∉(ms 0).closedSegment) : z.2<0 := by
    by_contra! above
    exact miss (member_at_height geo.left (side_at_closed_point line hit)
      (atApex.trans above) (by simpa only [finish] using (height_range hit).2))
  have above (i : Fin 4) (active : i≠0) (z : Point) (hit : z∈(ms i).closedSegment) : 0≤z.2 := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (active rfl).elim
    · exact rightAbove z hit
    · have level := level_at_closed_point geo.near hit
      rw [level]
      norm_num
    · have level := level_at_closed_point geo.far hit
      rw [level]
      linarith only [geo.heights]
  have apart : ∀ i j, i≠j → Disjoint (extended i).closedSegment (extended j).closedSegment := by
    have withLeft (i : Fin 4) (active : i≠0) : Disjoint (extended 0).closedSegment (extended i).closedSegment := by
      apply Set.disjoint_left.mpr
      intro z leftHit rightHit
      rw [same i active] at rightHit
      by_cases present : z∈(ms 0).closedSegment
      · exact Set.disjoint_left.mp (disjoint 0 i active.symm) present rightHit
      · exact (removed z leftHit present).not_ge (above i active z rightHit)
    intro i j distinct
    by_cases leftI : i=0
    · subst i
      exact withLeft j distinct.symm
    · by_cases leftJ : j=0
      · subst j
        exact (withLeft i leftI).symm
      · simpa only [same i leftI,same j leftJ] using disjoint i j distinct
  have extendedFits (i : Fin 4) (active : i≠3) : (apexRanges i).Fits (extended i) := by
    by_cases left : i=0
    · subst i
      refine ⟨by simpa [apexRanges,ranges,Face.fits] using line,?_,?_⟩
      · simp [apexRanges,ranges,Bounds.containsReal]
      · intro lo hi tag z onLine after before
        norm_num [apexRanges,ranges] at tag
        obtain ⟨rfl,rfl⟩ := tag
        have after' : (-1/50:ℝ)≤z.2 := by simpa [apexRanges,ranges,Face.coordReal,div_eq_mul_inv] using after
        have before' : z.2≤(4/5:ℝ) := by simpa [apexRanges,ranges,Face.coordReal] using before
        apply member_at_height line (by simpa [apexRanges,ranges,Face.signedReal] using onLine)
        · rw [start]
          exact (min_le_right _ _).trans after'
        · rw [finish]
          exact before'.trans enough
    · simpa only [same i left] using fits i left active
  have extendedFar : base (extended 3) K := by simpa only [same 3 (by decide)] using geo.far
  obtain ⟨lo,hi,width,escapeOn⟩ := escape_interval_at_apex_limit geo.heights extendedFits extendedFar apart
  have negative : (apexSlope:ℝ)<0 := by norm_num [apexSlope]
  have angleWidth : hi/(apexSlope:ℝ)<lo/(apexSlope:ℝ) := by
    apply (div_lt_iff_of_neg negative).mpr
    rw [div_mul_cancel₀ _ negative.ne]
    exact width
  obtain ⟨s,loS,hiS,regular⟩ := avoid_finite_lists (endpointSlopes ms source)
    (hi/apexSlope) (lo/apexSlope) angleWidth
  have interval : (apexSlope:ℝ)*s∈Set.Ioo lo hi := by
    exact ⟨by simpa only [mul_comm] using (lt_div_iff_of_neg negative).mp hiS,
      by simpa only [mul_comm] using (div_lt_iff_of_neg negative).mp loS⟩
  obtain ⟨_,_,longEscape,_⟩ := escapeOn _ interval
  have stop : EscapesWithReflectingTips ms ⟨source,((apexSlope:ℝ),(apexSlope:ℝ)*s)⟩ :=
    escape_after_retracting_below_mirrors geo.left line same contained removed above (by norm_num [source]) longEscape
  have faces (i : Fin 4) (active : i≠3) : (ranges i).face.fits (ms i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Face.fits] using geo.left
    · simpa [ranges,Face.fits] using geo.right
    · simpa [ranges,Face.fits] using geo.near
    · exact (active rfl).elim
  exact ⟨s,regular_escape_gives_common_interval negative.ne regular
    (source_clear_of_faces geo.heights faces geo.far) disjoint (.inl stop)⟩

private noncomputable def leftAim (k x y z : ℝ) : Ray := ⟨(x,y),((-k)*z-x,z-y)⟩

private theorem contact_after_missed_left {ms : Fin 4 → Mirror} {k q H K x y z : ℝ}
    (geo : Layout ms (-k) q H K) (left : (-k)*y<x) (right : x<q*y) (under : y<H)
    (targetPos : 0<z) (targetBelow : z<y) (missing : ((-k)*z,z)∉(ms 0).closedSegment)
    {i : Fin 4} {t : ℝ} (hit : ClosedContact (leftAim k x y z) (ms i) t) :
    i=1 ∧ (advance (leftAim k x y z).origin (leftAim k x y z).direction t).2<0 := by
  let a := advance (leftAim k x y z).origin (leftAim k x y z).direction t
  have down : z-y<0 := sub_neg.mpr targetBelow
  have leftStart : 0<x+k*y := by linarith only [left]
  have lower : a.2<y := by
    change y+t*(z-y)<y
    linarith only [mul_neg_of_pos_of_neg hit.1 down]
  rcases index_values i with rfl | rfl | rfl | rfl
  · have atLeft : sideValue (-k) a=0 := side_at_closed_point geo.left hit.2.1
    have formula : sideValue (-k) a=(1-t)*(x+k*y) := by
      dsimp only [a,leftAim,advance,sideValue]
      ring
    rw [formula] at atLeft
    have atOne : t=1 := by
      linarith only [(mul_eq_zero.mp atLeft).resolve_right leftStart.ne']
    have target : a=((-k)*z,z) := by
      dsimp only [a,leftAim,advance]
      rw [atOne]
      apply Prod.ext <;> dsimp only <;> ring
    exact (missing (target ▸ hit.2.1)).elim
  · refine ⟨rfl,?_⟩
    by_contra! height
    let coeff := x-q*y+(k+q)*z
    have atRight : sideValue q a=0 := side_at_closed_point geo.right hit.2.1
    have formula : (y-z)*sideValue q a=coeff*a.2-z*(x+k*y) := by
      dsimp only [a,leftAim,advance,sideValue,coeff]
      ring
    rw [atRight,mul_zero] at formula
    rcases le_total 0 coeff with pos | neg
    · have edge : coeff*y-z*(x+k*y)=(y-z)*(x-q*y) := by dsimp only [coeff]; ring
      have outside := mul_neg_of_pos_of_neg (sub_pos.mpr targetBelow) (sub_neg.mpr right)
      linarith only [formula,edge,outside,mul_le_mul_of_nonneg_left lower.le pos]
    · linarith only [formula,mul_nonpos_of_nonneg_of_nonpos height neg,mul_pos targetPos leftStart]
  · exact ((lower.trans under).ne (level_at_closed_point geo.near hit.2.1)).elim
  · exact ((lower.trans (under.trans geo.heights)).ne (level_at_closed_point geo.far hit.2.1)).elim

/-- A downward ray aimed at a missing point of the left support escapes
directly when the right mirror lies above the apex. -/
theorem common_interval_of_missing_left_point {ms : Fin 4 → Mirror} {k q H K x y z : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (xNonneg : 0≤x)
    (left : (-k)*y<x) (right : x<q*y) (under : y<H) (targetPos : 0<z) (targetBelow : z<y)
    (rightAbove : ∀ a∈(ms 1).closedSegment, 0≤a.2)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (missing : ((-k)*z,z)∉(ms 0).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(h,h*v)⟩ ∧ Escapes ms ⟨(x,y),(h,h*v)⟩) := by
  let h := (-k)*z-x
  let u := z-y
  let r := leftAim k x y z
  have west : h<0 := sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos kPos) targetPos).trans_le xNonneg)
  have clear (i : Fin 4) (t : ℝ) : ¬ClosedContact r (ms i) t := by
    intro hit
    obtain ⟨rfl,below⟩ := contact_after_missed_left geo left right under targetPos targetBelow missing hit
    exact below.not_ge (rightAbove _ hit.2.1)
  have initial : ClearPrefix ms ⟨(x,y),(h,u)⟩ [] r := .nil
  obtain ⟨ε,positive,near⟩ := both_escape_near_clear_path west.ne outside disjoint initial clear
  have denom := abs_pos.mpr west.ne
  refine ⟨h,u/h,west.ne,ε/|h|,div_pos positive denom,fun v close => ?_⟩
  have scaled : |h*v-u|<ε := by
    have eq : h*v-u=h*(v-u/h) := by field_simp [west.ne]
    rw [eq,abs_mul,mul_comm]
    exact (lt_div_iff₀ denom).mp close
  obtain ⟨_,_,_,escapes⟩ := near (h*v) scaled
  exact escapes

private theorem escape_after_below_apex_right_hit {ms : Fin 4 → Mirror} {k q H K : ℝ} {r : Ray} {t : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (capHigh : 0<H)
    (westSide : sideValue q r.origin<0) (west : r.direction.1<0)
    (sufficient : (q*q-1)*(-r.direction.2)<2*q*(-r.direction.1))
    (hit : ClosedContact r (ms 1) t) (below : (advance r.origin r.direction t).2<0) :
    EscapesWithReflectingTips ms (afterHit r (ms 1) t) := by
  let b := afterHit r (ms 1) t
  have onRight : sideValue q b.origin=0 := side_at_closed_point geo.right hit.2.1
  have onLine := sideValue_advance q r.origin r.direction t
  change sideValue q b.origin=sideValue q r.origin+t*sideValue q r.direction at onLine
  have toward : 0<sideValue q r.direction := by
    rw [onRight] at onLine
    by_contra! other
    linarith only [onLine,westSide,mul_nonpos_of_nonneg_of_nonpos hit.1.le other]
  have away : sideValue q b.direction<0 := by
    change sideValue q (reflected (ms 1) r.direction)<0
    rw [own_turn geo.right]
    exact neg_neg_of_pos toward
  have flip := AcuteCapRates.reflection geo.right r.direction.1 r.direction.2
  rw [Prod.eta] at flip
  have bWest : b.direction.1<0 := by
    change (reflected (ms 1) r.direction).1<0
    rw [flip]
    apply add_neg west
    apply div_neg_of_neg_of_pos _ (AcuteCapRates.denom_pos q)
    dsimp only [sideValue] at toward
    linarith only [toward]
  have vertical : b.direction.2*(1+q*q)=(q*q-1)*(-r.direction.2)-2*q*(-r.direction.1) := by
    have kick := AcuteCapRates.kick_eq q r.direction.1 r.direction.2
    change (reflected (ms 1) r.direction).2*(1+q*q)=_
    rw [flip]
    dsimp only [AcuteCapRates.turn]
    nlinarith only [congrArg (fun a : ℝ => q*a) kick]
  have bDown : b.direction.2<0 := by
    apply neg_of_mul_neg_left _ (AcuteCapRates.denom_pos q).le
    rw [vertical]
    exact sub_neg.mpr sufficient
  have originWest : b.origin.1<0 := by
    rw [sub_eq_zero.mp onRight]
    exact mul_neg_of_pos_of_neg qPos below
  refine ⟨[],b,.nil _,fun eq => bDown.ne (congrArg Prod.snd eq),?_⟩
  intro i s contact
  let point := advance b.origin b.direction s
  have low : point.2<0 := add_neg below (mul_neg_of_pos_of_neg contact.1 bDown)
  rcases index_values i with rfl | rfl | rfl | rfl
  · have position : point.1=(-k)*point.2 := sub_eq_zero.mp (side_at_closed_point geo.left contact.2.1)
    have movingWest : point.1<0 := add_neg originWest (mul_neg_of_pos_of_neg contact.1 bWest)
    rw [position] at movingWest
    exact (mul_pos_of_neg_of_neg (neg_neg_of_pos kPos) low).not_gt movingWest
  · have eq := side_at_closed_point geo.right contact.2.1
    rw [sideValue_advance,onRight,zero_add] at eq
    exact (mul_neg_of_pos_of_neg contact.1 away).ne eq
  · exact (low.trans capHigh).ne (level_at_closed_point geo.near contact.2.1)
  · exact (low.trans (capHigh.trans geo.heights)).ne (level_at_closed_point geo.far contact.2.1)

/-- Downward slope of the left aim in the chart with horizontal speed −1. -/
noncomputable def leftAimSlope (k x y z : ℝ) : ℝ := (y-z)/(x+k*z)

/-- A ray aimed at a missing left point can reflect below the apex on the
right mirror. Under this source inequality that reflection still goes
down and west, so it is the last reflection. -/
theorem escape_of_missing_left_point {ms : Fin 4 → Mirror} {k q H K x y z : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLo : 1≤q) (xNonneg : 0≤x)
    (left : (-k)*y<x) (right : x<q*y) (under : y<H) (targetPos : 0<z) (targetBelow : z<y)
    (sourceSlope : (q*q-1)*y≤2*q*x)
    (missing : ((-k)*z,z)∉(ms 0).closedSegment) :
    EscapesWithReflectingTips ms ⟨(x,y),(-1,-leftAimSlope k x y z)⟩ := by
  let r := leftAim k x y z
  have qPos : 0<q := zero_lt_one.trans_le qLo
  have uPos : 0<x+k*z := add_pos_of_nonneg_of_pos xNonneg (mul_pos kPos targetPos)
  have west : r.direction.1<0 := by
    change (-k)*z-x<0
    linarith only [uPos]
  have capHigh := targetPos.trans (targetBelow.trans under)
  have westSide : sideValue q r.origin<0 := sub_neg.mpr right
  have square : 0≤q*q-1 := by nlinarith only [qLo,sq_nonneg (q-1)]
  have sufficient : (q*q-1)*(-r.direction.2)<2*q*(-r.direction.1) := by
    change (q*q-1)*(-(z-y))<2*q*(-((-k)*z-x))
    have less := mul_le_mul_of_nonneg_left targetPos.le square
    have more := mul_pos (show 0<2*q by positivity) (mul_pos kPos targetPos)
    nlinarith only [sourceSlope,less,more]
  have escape : EscapesWithReflectingTips ms r := by
    apply escape_if_every_first_continuation_escapes (fun eq => west.ne (congrArg Prod.fst eq))
    intro i t first
    obtain ⟨eq,below⟩ := contact_after_missed_left geo left right under targetPos targetBelow missing first.1
    subst i
    exact escape_after_below_apex_right_hit geo kPos qPos capHigh westSide west sufficient first.1 below
  have scaled := rescale_tip_escape (inv_pos.mpr uPos) escape
  have ray : rescale (x+k*z)⁻¹ r=⟨(x,y),(-1,-leftAimSlope k x y z)⟩ := by
    change (⟨(x,y),((x+k*z)⁻¹*((-k)*z-x),(x+k*z)⁻¹*(z-y))⟩ : Ray)=_
    congr 1
    apply Prod.ext <;> dsimp only [leftAimSlope] <;> field_simp [uPos.ne'] <;> ring
  rwa [ray] at scaled

/-- A gap on the left support gives an open set of launch directions even
if the right mirror can reflect rays below the apex. -/
theorem common_interval_of_missing_left_any_right {ms : Fin 4 → Mirror} {k q H K x y z : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qLo : 1≤q) (xNonneg : 0≤x)
    (left : (-k)*y<x) (right : x<q*y) (under : y<H) (targetPos : 0<z) (targetBelow : z<y)
    (sourceSlope : (q*q-1)*y≤2*q*x) (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (missing : ((-k)*z,z)∉(ms 0).closedSegment) :
    ∃ s, HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨(x,y),(-1,-v)⟩ ∧ Escapes ms ⟨(x,y),(-1,-v)⟩) := by
  obtain ⟨lo,hi,width,gap⟩ : ∃ lo hi : ℝ, lo<hi ∧ ∀ w∈Set.Ioo lo hi,
      0<w ∧ w<y ∧ ((-k)*w,w)∉(ms 0).closedSegment := by
    let first := min (ms 0).startPoint.2 (ms 0).endPoint.2
    let last := max (ms 0).startPoint.2 (ms 0).endPoint.2
    by_cases early : z<first
    · refine ⟨0,min first y,targetPos.trans (lt_min early targetBelow),?_⟩
      intro w hw
      refine ⟨hw.1,hw.2.trans_le (min_le_right _ _),fun on => ?_⟩
      exact (hw.2.trans_le (min_le_left _ _)).not_ge (height_range on).1
    · have late : last<z := lt_of_not_ge (fun ends => missing (tilted_closed geo.left (le_of_not_gt early) ends))
      refine ⟨max 0 last,y,(max_lt targetPos late).trans targetBelow,?_⟩
      intro w hw
      refine ⟨(le_max_left _ _).trans_lt hw.1,hw.2,fun on => ?_⟩
      exact ((le_max_right _ _).trans_lt hw.1).not_ge (height_range on).2
  let inverse (v : ℝ) := (y-x*v)/(1+k*v)
  obtain ⟨w,loW,hiW,avoids⟩ := avoid_finite_lists
    (fun n => (endpointSlopes ms (x,y) n).map inverse) lo hi width
  obtain ⟨wPos,wBelow,miss⟩ := gap w ⟨loW,hiW⟩
  let s := leftAimSlope k x y w
  have positive : 0<x+k*w := add_pos_of_nonneg_of_pos xNonneg (mul_pos kPos wPos)
  have sPos : 0<s := div_pos (sub_pos.mpr wBelow) positive
  have recovered : inverse s=w := by
    apply (div_eq_iff (show 1+k*s≠0 by positivity)).mpr
    have eq : s*(x+k*w)=y-w := div_mul_cancel₀ _ positive.ne'
    nlinarith only [eq]
  have regular (n : ℕ) : s∉endpointSlopes ms (x,y) n := by
    intro present
    exact avoids n (List.mem_map.mpr ⟨s,present,recovered⟩)
  have escape := escape_of_missing_left_point geo kPos qLo xNonneg left right under wPos wBelow sourceSlope miss
  have interval := regular_escape_gives_common_interval (h := -1) (by norm_num) regular outside disjoint
    (.inl (by simpa only [neg_one_mul] using escape))
  exact ⟨s,by simpa only [neg_one_mul] using interval⟩

theorem common_interval_of_right_below_apex {ms : Fin 4 → Mirror} {k q H K x y : ℝ}
    (geo : Layout ms (-k) q H K) (kPos : 0<k) (qPos : 0<q) (xNonneg : 0≤x)
    (left : (-k)*y<x) (under : y<H)
    (rightBelow : ∀ z∈(ms 1).closedSegment, z.2<0)
    (outside : ∀ i, (x,y)∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    HoldsNear (-1/(k+1)) (fun v => EscapesWithReflectingTips ms ⟨(x,y),(k+1,(k+1)*v)⟩ ∧
      Escapes ms ⟨(x,y),(k+1,(k+1)*v)⟩) := by
  let r : Ray := ⟨(x,y),(k+1,-1)⟩
  have east : 0<k+1 := by linarith only [kPos]
  have clear (i : Fin 4) (t : ℝ) : ¬ClosedContact r (ms i) t := by
    intro hit
    let z := advance r.origin r.direction t
    have xPos : 0<z.1 := add_pos_of_nonneg_of_pos xNonneg (mul_pos hit.1 east)
    have yBelow : z.2<y := by
      change y+t*(-1)<y
      linarith only [hit.1]
    rcases index_values i with rfl | rfl | rfl | rfl
    · have line : sideValue (-k) z=0 := side_at_closed_point geo.left hit.2.1
      dsimp only [z,r,advance,sideValue] at line
      nlinarith only [line,left,hit.1]
    · have line : z.1=q*z.2 := sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1)
      exact xPos.not_gt (line.symm ▸ mul_neg_of_pos_of_neg qPos (rightBelow z hit.2.1))
    · exact (yBelow.trans under).ne (level_at_closed_point geo.near hit.2.1)
    · exact (yBelow.trans (under.trans geo.heights)).ne (level_at_closed_point geo.far hit.2.1)
  have initial : ClearPrefix ms ⟨(x,y),(k+1,-1)⟩ [] r := .nil
  obtain ⟨ε,positive,near⟩ := both_escape_near_clear_path east.ne' outside disjoint initial clear
  refine ⟨ε/(k+1),div_pos positive east,fun v close => ?_⟩
  have scaled : |(k+1)*v-(-1)|<ε := by
    have eq : (k+1)*v-(-1)=(k+1)*(v-(-1/(k+1))) := by field_simp [east.ne']
    rw [eq,abs_mul,abs_of_pos east,mul_comm]
    exact (lt_div_iff₀ east).mp close
  obtain ⟨_,_,_,escapes⟩ := near ((k+1)*v) scaled
  exact escapes

/-- The left and right mirrors can have arbitrary endpoints on their
supports. Absence of a direct or one-reflection escape forces the left
mirror to cover the apex. Disjointness places the right mirror entirely
on one side of the apex, where the corresponding escape argument applies. -/
theorem common_interval_for_all_tilted_extents {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (fits : ∀ i, i≠0 → i≠3 → (apexRanges i).Fits (ms i))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨source,(h,h*v)⟩ ∧ Escapes ms ⟨source,(h,h*v)⟩) := by
  by_contra noInterval
  have faces (i : Fin 4) (active : i≠3) : (ranges i).face.fits (ms i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Face.fits] using geo.left
    · simpa [ranges,Face.fits] using geo.right
    · simpa [ranges,Face.fits] using geo.near
    · exact (active rfl).elim
  have outside := source_clear_of_faces geo.heights faces geo.far
  have required (z : ℝ) (pos : 0<z) (leTop : z≤4/5) : ((-9)*z,z)∈(ms 0).closedSegment := by
    by_contra missing
    obtain ⟨s,near⟩ := common_interval_of_missing_left_any_right geo (by norm_num) (by norm_num)
      (by norm_num [source]) (by norm_num [source]) (by norm_num [source]) (by norm_num [source]) pos
      (leTop.trans_lt (by norm_num [source])) (by norm_num [source]) outside disjoint missing
    apply noInterval
    exact ⟨-1,s,by norm_num,by simpa only [neg_one_mul,source] using near⟩
  have atApex : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0 := by
    by_contra! positive
    let z := min ((min (ms 0).startPoint.2 (ms 0).endPoint.2)/2) (2/5)
    have zPos : 0<z := lt_min (half_pos positive) (by norm_num)
    have zTop : z≤4/5 := (min_le_right _ _).trans (by norm_num)
    have zBelow : z<min (ms 0).startPoint.2 (ms 0).endPoint.2 :=
      (min_le_left _ _).trans_lt (half_lt_self positive)
    exact zBelow.not_ge (height_range (required z zPos zTop)).1
  have enough : (4/5:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2 :=
    (height_range (required (4/5) (by norm_num) le_rfl)).2
  by_cases above : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2
  · have rightAbove (z : Point) (hit : z∈(ms 1).closedSegment) : 0≤z.2 := above.trans (height_range hit).1
    obtain ⟨s,near⟩ := common_interval_with_left_covering_apex geo fits rightAbove atApex enough disjoint
    exact noInterval ⟨(apexSlope:ℝ),s,by norm_num [apexSlope],near⟩
  · have below : max (ms 1).startPoint.2 (ms 1).endPoint.2<0 := by
      by_contra! nonnegative
      have leftApex : (0,0)∈(ms 0).closedSegment := by
        simpa using tilted_closed geo.left atApex ((by norm_num : (0:ℝ)≤4/5).trans enough)
      have rightApex : (0,0)∈(ms 1).closedSegment := by
        simpa using tilted_closed geo.right (le_of_not_ge above) nonnegative
      exact Set.disjoint_left.mp (disjoint 0 1 (by decide)) leftApex rightApex
    have rightBelow (z : Point) (hit : z∈(ms 1).closedSegment) : z.2<0 := (height_range hit).2.trans_lt below
    exact noInterval ⟨9+1,-1/(9+1),by norm_num,common_interval_of_right_below_apex geo
      (by norm_num) (by norm_num) (by norm_num [source]) (by norm_num [source]) (by norm_num [source])
      rightBelow outside disjoint⟩

/-- The earlier above-apex case of the arbitrary-extent theorem. -/
theorem common_interval_for_all_left_extents {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (fits : ∀ i, i≠0 → i≠3 → (apexRanges i).Fits (ms i))
    (_rightAbove : ∀ z∈(ms 1).closedSegment, 0≤z.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨source,(h,h*v)⟩ ∧ Escapes ms ⟨source,(h,h*v)⟩) :=
  common_interval_for_all_tilted_extents geo fits disjoint

/-- For these supports and source, coverage of one interval on the lower
horizontal mirror suffices for an open escape interval. The other three
segments can have arbitrary endpoints, and both horizontal spans can
extend arbitrarily far subject to pairwise disjointness. -/
theorem common_interval_with_lower_coverage {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (covers : ∀ z∈Set.Icc (-7:ℝ) (-27/10), (z,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨source,(h,h*v)⟩ ∧ Escapes ms ⟨source,(h,h*v)⟩) := by
  have fits (i : Fin 4) (notLeft : i≠0) (notFar : i≠3) : (apexRanges i).Fits (ms i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · exact (notLeft rfl).elim
    · refine ⟨by simpa [apexRanges,Face.fits] using geo.right,?_,?_⟩
      · simp [apexRanges,Bounds.containsReal]
      · intro lo hi tag
        simp [apexRanges] at tag
    · refine ⟨by simpa [apexRanges,Face.fits] using geo.near,?_,?_⟩
      · simp [apexRanges,Bounds.containsReal]
      · intro lo hi tag z onLine after before
        norm_num [apexRanges] at tag
        obtain ⟨rfl,rfl⟩ := tag
        have height : z.2=1 := by simpa [apexRanges,Face.signedReal,sub_eq_zero] using onLine
        rw [show z=(z.1,1) from Prod.ext rfl height]
        apply covers
        exact ⟨by simpa [apexRanges,Face.coordReal] using after,
          by simpa [apexRanges,Face.coordReal,neg_div] using before⟩
    · exact (notFar rfl).elim
  exact common_interval_for_all_tilted_extents geo fits disjoint

#print axioms common_interval_with_left_covering_apex
#print axioms common_interval_of_missing_left_point
#print axioms escape_of_missing_left_point
#print axioms common_interval_of_missing_left_any_right
#print axioms common_interval_for_all_tilted_extents
#print axioms common_interval_with_lower_coverage
#print axioms common_interval_for_all_left_extents

end OMA.S_mo_286155.ObtuseDeepShortLeft
