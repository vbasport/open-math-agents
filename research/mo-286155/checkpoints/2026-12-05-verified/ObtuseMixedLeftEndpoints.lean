import ObtuseMixedCapBand

namespace OMA.S_mo_286155.ObtuseMixedLeftEndpoints

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorTipConventions MirrorEndpointEvents
open ReflectingPolynomialCertificate
open ObtuseLowerCornerAngularInterval (range_fits_of_endpoint_bounds)
open ObtuseMixedCapBand (alternatingLaunch alternating_launch_origin alternating_launch_valid
  escape_or_left_coverage first_at_apex_of_lower_clear heightCoordinate
  height_coordinate_bounds height_eq upperHeight)

private structure Band where
  lower : Option ℚ
  upper : Option ℚ
  caps : List (Fin 4)

private def bands (i : Fin 6) : Band :=
  match i.val with
  | 0 => ⟨none,some (-691/100),List.replicate 12 2⟩
  | 1 => ⟨some (-691/100),some (-587/100),[2] ++ List.replicate 11 3 ++ [2]⟩
  | 2 => ⟨some (-587/100),some (-586/100),[2,2] ++ List.replicate 8 3 ++ [2,2]⟩
  | 3 => ⟨some (-586/100),some (-479/100),List.replicate 12 3 ++ [2]⟩
  | 4 => ⟨some (-479/100),some (-477/100),[2] ++ List.replicate 10 3 ++ [2]⟩
  | _ => ⟨some (-477/100),none,List.replicate 13 3⟩

@[simp] private theorem third_band_index : (3:Fin 6).val=3 := rfl
@[simp] private theorem fourth_band_index : (4:Fin 6).val=4 := rfl
@[simp] private theorem fifth_band_index : (5:Fin 6).val=5 := rfl

private def Band.Contains (b : Band) (x : ℝ) : Prop :=
  (∀ lo, b.lower=some lo → (lo:ℝ)≤x) ∧ (∀ hi, b.upper=some hi → x≤(hi:ℝ))

private theorem bands_cover (x : ℝ) : ∃ i, (bands i).Contains x := by
  rcases le_or_gt x (-691/100) with low | west
  · refine ⟨0,?_⟩
    simpa [Band.Contains,bands,neg_div] using low
  rcases le_or_gt x (-587/100) with low | middle
  · refine ⟨1,?_⟩
    simpa [Band.Contains,bands,neg_div] using And.intro west.le low
  rcases le_or_gt x (-586/100) with low | east
  · refine ⟨2,?_⟩
    simpa [Band.Contains,bands,neg_div] using And.intro middle.le low
  rcases le_or_gt x (-479/100) with low | higher
  · refine ⟨3,?_⟩
    simpa [Band.Contains,bands,neg_div] using And.intro east.le low
  rcases le_or_gt x (-477/100) with low | high
  · refine ⟨4,?_⟩
    simpa [Band.Contains,bands,neg_div] using And.intro higher.le low
  · refine ⟨5,?_⟩
    simpa [Band.Contains,bands,neg_div] using high.le

private def leftSpan : Option (Linear × Linear) := some (.const 0,.const (91/100))

private def ranges (b : Band) (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-9),⟨none,none⟩,leftSpan⟩
  | 1 => ⟨.tilt 8,⟨none,none⟩,none⟩
  | 2 => ⟨.flat (.const 1),⟨b.lower.map Linear.const,none⟩,
      b.upper.map fun x => (.const x,.const (-14/5))⟩
  | _ => ⟨.flat upperHeight,⟨none,none⟩,none⟩

private def departure (b : Band) (r : SourceBox.BoxRay) : Bool :=
  if b.caps.length=12 then SourceBox.eastwardDeparture (-9) 8 r
  else SourceBox.southeastVelocity (-9) r

private def terminal (b : Band) (r : SourceBox.BoxRay) : Bool :=
  SourceBox.clearsMirror (ranges b 2) r &&
    SourceBox.apexApproach (-9) 8 upperHeight leftSpan (departure b) r

private def checkBand (b : Band) : Bool :=
  let start := alternatingLaunch b.caps
  SourceBox.moves start && SourceBox.checkTo (ranges b) (terminal b) (2*b.caps.length) start

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bands_checked (i : Fin 6) : checkBand (bands i)=true := by
  have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases values with h | h | h | h | h | h
  · rw [show i=(0:Fin 6) from Fin.ext h]
    decide +kernel
  · rw [show i=(1:Fin 6) from Fin.ext h]
    decide +kernel
  · rw [show i=(2:Fin 6) from Fin.ext h]
    decide +kernel
  · rw [show i=(3:Fin 6) from Fin.ext h]
    decide +kernel
  · rw [show i=(4:Fin 6) from Fin.ext h]
    decide +kernel
  · rw [show i=(5:Fin 6) from Fin.ext h]
    decide +kernel

private theorem fits_of_band {ms : Fin 4 → Mirror} {K : ℝ} {b : Band}
    (geo : Layout ms (-9) 8 1 K)
    (leftLow : min (ms 0).startPoint.2 (ms 0).endPoint.2≤0)
    (leftHigh : (91/100:ℝ)≤max (ms 0).startPoint.2 (ms 0).endPoint.2)
    (nearHigh : (-14/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (inside : b.Contains (min (ms 2).startPoint.1 (ms 2).endPoint.1)) :
    ∀ i, (ranges b i).Fits (heightCoordinate K) (ms i) := by
  have lowerBounds (x : ℝ) (hx : min (ms 2).startPoint.1 (ms 2).endPoint.1≤x) :
      (ranges b 2).possible.holds (heightCoordinate K) x := by
    constructor
    · intro floor tag
      cases e : b.lower with
      | none => simp [ranges,e] at tag
      | some lo =>
        have eq : Linear.const lo=floor := Option.some.inj (by simpa [ranges,e] using tag)
        subst floor
        simpa [Linear.const,Linear.at] using (inside.1 lo e).trans hx
    · simp [ranges]
  intro i
  apply range_fits_of_endpoint_bounds
  · rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Support.fits] using geo.left
    · simpa [ranges,Support.fits] using geo.right
    · simpa [ranges,Support.fits,Linear.const,Linear.at] using geo.near
    · simpa [ranges,Support.fits,height_eq] using geo.far
  · rcases index_values i with rfl | rfl | rfl | rfl
    · simp [ranges,Bounds.holds]
    · simp [ranges,Bounds.holds]
    · exact ⟨lowerBounds _ le_rfl,lowerBounds _ min_le_max⟩
    · simp [ranges,Bounds.holds]
  · intro lo hi tag
    rcases index_values i with rfl | rfl | rfl | rfl
    · have eq : (Linear.const 0,Linear.const (91/100))=(lo,hi) :=
        Option.some.inj (by simpa [ranges,leftSpan] using tag)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simpa [ranges,Support.coordReal,Linear.const,Linear.at] using And.intro leftLow leftHigh
    · simp [ranges] at tag
    · cases e : b.upper with
      | none => simp [ranges,e] at tag
      | some endpoint =>
        have eq : (Linear.const endpoint,Linear.const (-14/5))=(lo,hi) :=
          Option.some.inj (by simpa [ranges,e] using tag)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simpa [ranges,Support.coordReal,Linear.const,Linear.at,neg_div] using
          And.intro (inside.2 endpoint e) nearHigh
    · simp [ranges] at tag

private theorem terminal_sound {ms : Fin 4 → Mirror} {K : ℝ} {b : Band}
    (geo : Layout ms (-9) 8 1 K) (p : SourceBox.Parameter)
    (height : upperHeight.at p.u=K) (fit : ∀ i, (ranges b i).Fits p.u (ms i))
    (r : SourceBox.BoxRay) (good : SourceBox.valid p r) (checked : terminal b r=true) :
    EscapesWithReflectingTips ms (SourceBox.rayAt p r) := by
  obtain ⟨lowerClear,approach⟩ := (Bool.and_eq_true _ _).mp checked
  obtain ⟨t,hit,apex,west,below,down,out,validOut,route,ray⟩ :=
    SourceBox.apex_approach_sound p (show
      ((⟨.tilt (-9),⟨none,none⟩,leftSpan⟩ : ContactRange)).Fits p.u (ms 0) from fit 0)
      good approach
  have first := first_at_apex_of_lower_clear geo hit apex (by simpa using west)
    (height ▸ below) down (SourceBox.clears_mirror_sound p (fit 2) good lowerClear)
  apply ObtuseCapTipHandoff.prepend_closed_prefix (.hit first (.nil _))
  by_cases short : b.caps.length=12
  · have direction : SourceBox.eastwardDeparture (-9) 8 out=true := by
      simpa [departure,short] using route
    have arrival := SourceBox.eastward_departure_sound p validOut direction
    rw [ray] at arrival
    obtain ⟨left,right,up,fast⟩ := arrival
    exact (ObtuseUpperLeftDeparture.both_escape_from_closed_east_side geo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using left) (by simpa using right) up (by simpa using fast)).1
  · have direction : SourceBox.southeastVelocity (-9) out=true := by
      simpa [departure,short] using route
    have travel := SourceBox.southeast_velocity_sound p direction
    rw [ray] at travel
    obtain ⟨falls,east,away⟩ := travel
    exact ⟨[],_,.nil _,fun zero => east.ne' (congrArg Prod.fst zero),
      ObtuseLongApexEscape.clear_southeast_from_apex geo apex falls east (by simpa using away)⟩

/-- The left endpoint of the lower mirror can be anywhere. The other
three mirror spans are free, and the lower right endpoint reaches -2.8. -/
theorem escape_with_free_lower_left_endpoint {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (nearHigh : (-14/5:ℝ)≤max (ms 2).startPoint.1 (ms 2).endPoint.1)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(686/125,49/50),v⟩ := by
  rcases escape_or_left_coverage (top := 91/100) geo (by norm_num) (by norm_num) disjoint
    with escaped | ⟨leftLow,leftHigh⟩
  · exact escaped
  obtain ⟨i,inside⟩ := bands_cover (min (ms 2).startPoint.1 (ms 2).endPoint.1)
  obtain ⟨moving,good⟩ := (Bool.and_eq_true _ _).mp (bands_checked i)
  obtain ⟨uPos,uLe⟩ := height_coordinate_bounds geo.heights small
  let p : SourceBox.Parameter :=
    ⟨heightCoordinate K,0,0,uPos,uLe,by constructor <;> norm_num,by constructor <;> norm_num⟩
  have fit := fits_of_band geo leftLow leftHigh nearHigh inside
  have departed := SourceBox.checkTo_sound p Function.surjective_id fit
    (terminal_sound geo p (height_eq K) fit) (alternating_launch_valid p (bands i).caps) good
  have nonzero := SourceBox.moves_at p moving
  have origin := alternating_launch_origin p (bands i).caps
  cases e : SourceBox.rayAt p (alternatingLaunch (bands i).caps) with
  | mk o v =>
    have point : o=(686/125,49/50) := by simpa [e] using origin
    subst o
    exact ⟨v,by simpa [e] using nonzero,by simpa [e] using departed⟩

#print axioms SourceBox.clears_mirror_sound
#print axioms SourceBox.apex_approach_sound
#print axioms SourceBox.southeast_velocity_sound
#print axioms escape_with_free_lower_left_endpoint

end OMA.S_mo_286155.ObtuseMixedLeftEndpoints
