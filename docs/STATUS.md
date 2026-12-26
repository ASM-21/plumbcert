# Status

The honest paragraph, in one place, as of v0.1.0.

## What was extended in this pass

The repository arrived at this pass already building and already calling itself
done. Treating that as unproven turned up three things.

**A real defect.** Mutation testing, added in this pass, perturbs each constant
in a generated module and re-runs the full gate. It found a hand-written
`tolstack` theorem whose window constants could be changed to produce a
*different but still true* statement. That is the failure mode an axiom audit
cannot catch, and the repo's own method document had called it mechanically
undetectable. It is now pinned by `axialGap_interval_is_exact`. The first
version of the mutation operator was also wrong, perturbing in one direction
only, which cannot kill constants inside `= false` assertions; it now tries
several directions and reports a constant as free only if every wrong value
passes.

**A reduced claim.** A literature search was run after the results existed
rather than before. It cost the project its headline. The method is the
certifying algorithms paradigm and is decades old; two of the five tools
(`dimcert`, `lyapcert`) are re-instantiations of work that already exists,
including in Lean 4. Both READMEs now say so in their own words, and
[RELATED-WORK.md](RELATED-WORK.md) records what the search changed rather than
quietly fixing the framing.

**Publication hygiene.** Apache-2.0 with a NOTICE recording the provenance of
every bundled input, a complete citation file, an employer-independence
statement enforced by a build guard, and two renames forced by collision
evidence: `plumbline` is taken on PyPI, and `dimcheck` collided directly with an
existing physics dimension checker in the same domain.

**A second stage for tolstack.** Stage 1C adds 2D position tolerances with MMC
and RFS for pin-in-hole fits (39 theorems): the virtual-condition check is
proved to decide assembly exactly, the MMC bonus is proved to accept only more,
and a concrete RFS rejection of a part that provably assembles is checked by
the kernel. Mutation testing on its worked examples found one pair of unpinned
witness coordinates, now fixed.

**A third stage for tolstack.** Stage 1D (69 theorems) makes parts float. The
exact two-hole floating-fastener condition, where the holes trade margin, is
proved, along with two floating bolts between floating plates, a floating
two-hole part on a floating two-pin part, datum feature shift on a single datum
feature, and composite position frames, where the upper segment is proved not
to affect a floating assembly at all. Each exact result is proved in both
directions and returns the blocking parts when it rejects. A full mutation pass
on the worked examples found two unpinned literals in a rejected inspection
pair; the example was rebuilt on a 0.120/0.121 boundary and all 77 literals are
now pinned. The JSON-to-Lean generator had a layout bug that only the new
round-trip tests caught: certificates for the new joint types did not parse.
Placements are translation only, and that is the main remaining gap.

**A fourth stage for tolstack.** Stage 1E (22 theorems) lets floating parts
turn. Every two-feature exact result from Stage 1D is proved to stay exact when
the floating part may also rotate by any angle, because a rigid placement keeps
the spacing the blocking parts were chosen to break. A kernel-checked three-pin
part fits after a 1.15° turn and by no slide, so for larger patterns rotation
does matter and the slide-only checks are conservative. A full mutation pass on
the example pins 64 of 66 literals; the other two are the slide after the turn,
which has real slack inside the clearance, and the exact landing is pinned by a
separate theorem.

**A fifth stage for tolstack.** Stage 1F (45 theorems) certifies 2D vector
loops whose closure involves angles. Angles enter through their half-angle
tangent, so a solved loop is a ratio of polynomials, and a band on it is proved
by interval evaluation over a tree of splits at every rational point of the
tolerance box, in core Lean. The checker is sound but not complete, so each
band also carries in-tolerance builds attaining both ends to one resolution
step. Worked examples are a one-way roller clutch, a cylinder in a V-block with
a toleranced V angle, and a tilted post, where an in-tolerance part sits 15 µm
below the linearized worst case. A full mutation pass on the two new example modules
pins 109 of 110 literals; the one left is the upper bound of a window that
fails at its low end. The first pass found twelve witness coordinates no
theorem pinned, because a build written out twice could be changed in one
place; the builds are now named once.

**A sixth stage for tolstack.** Stage 1G (21 theorems) closes the any-size
gap Stage 1D left for floating patterns under slides. A pattern of any number of
pins in holes, each pattern located only to itself, goes together for every
conforming pair of parts if and only if every pin clears its hole at MMC and
every two fits' margins sum to at least zero. Both directions are constructive:
an explicit rational slide when it passes, and a blocking build at true
position when it fails. A three-dowel cover that the per-fit rule rejects is
proved to always go on, with no slack. Rotation for three or more features is
still only argued on paper.

**A seventh stage for tolstack.** Stage 1H (67 theorems) certifies loops
whose closure has no closed form, such as a four-bar's rocker angle or a
follower on an eccentric cam, from the closure residual alone. The certificate
is the one-dimensional interval Newton test with a divided difference in place
of the derivative, so it stays algebraic: every closure on the branch is proved
inside the band and unique there, and witness builds show each end attained to
two resolution steps or better. The four-bar would not certify with plain
interval bounds, whose error is first order in the box; a centred bound, proved
by telescoping divided differences, makes it second order, and the four-bar then
certifies in 60 leaf boxes. With the crank where the rocker bottoms out, a
kernel-checked build closes 0.0076° above the linearized top. Existence of a
closure for a real build rests on the intermediate value theorem, which is a
paper step.

**An eighth stage for tolstack.** Stage 1I (36 theorems) certifies loops with
two coupled unknowns, such as a four-bar's coupler and rocker angles from the
loop's two components, without eliminating either. An exclusion tree proves
every closure on the branch lies in the band box, using the residuals and two
integer combinations of them; a slope determinant, from divided differences
along a two-step path between two closures, proves there is one configuration
per build. Lean checks Poincaré–Miranda face conditions for four witness
builds, one per band end, each within 4 resolution units; that a closure then
exists is the Poincaré–Miranda theorem, a paper step. The rocker band agrees
with Stage 1H's single-residual certificate for the same linkage.

**A ninth stage for tolstack.** Stage 1J (81 theorems) removes Stage 1I's
limit of two unknowns. Uniqueness no longer uses a determinant: the residuals
are combined by an integer matrix near the inverse slope matrix, and if every
row of the interval slope matrix of the combinations is strictly diagonally
dominant over the band, two closures coincide (a largest-component argument,
`dom_zero`). A checked integer left inverse shows the combinations vanish only
where the residuals do. Two worked examples with three unknowns each: a 25 mm
ball seated on three 10 mm balls (centre x within ±0.020 mm, y within
±0.022 mm, height 13.983 to 14.045 mm) and a plate in a 3-2-1 pin nest (corner
within 0.025 mm, rotation between -0.0230° and 0.0230°). Each band is the tightest integer
band, checked in the tests against closed-form solutions at every corner
build, and every band end has a witness build with a Miranda box within 1
unit of it. Run as a loop with two unknowns, the general checker reproduces Stage
1I's four-bar bands exactly. Existence is again the Poincaré–Miranda theorem,
a paper step.

**A tenth stage for tolstack.** Stage 1K (46 theorems) adds a datum
reference frame on fixed pins. A bracket datumed `A|B|C` sits on a fixed
round pin in hole `B` and a fixed diamond pin in slot `C`; a hole larger than
its pin lets the frame slide and a slot wider than its pin lets it turn, so
the frame moves with the datum sizes. The poses form a region cut out by three
polynomial inequalities, and a new region checker (`Region.pos_of_check`)
proves a bound over it from split trees whose leaves carry integer
Karush–Kuhn–Tucker weights. For the worked bracket (four 6.6 mm holes at
position ⌀0.2 at MMC, virtual condition 6.400 mm) the frame moves the far
holes by under 44.10 µm (diametral), attained above 44.00 µm, so a 6.355 mm
stud at basic always enters, with 0.9 µm to spare. A 6.370 mm stud passes the
usual "add hole `B`'s clearance" allowance (28 µm) but Lean checks a
conforming bracket and pose where it is blocked: the allowance misses the
turn. 2D in the plane of `A`; the reading of Y14.5 for `B` and `C` at RMB, a
perfect fixture, and rational to real poses are paper steps.

## What is genuinely done

Five Lean developments, 688 theorems, no `sorry`, no axioms beyond the standard
three, no dependencies including mathlib. Every checker is proved sound, and
every one except the Stage 1F, 1H, 1I, 1J and 1K interval splitters is also constructively
complete, so rejections return the counterexample; the splitters' bands carry
witness builds instead. Every
generated certificate is regenerated and diffed by the gate. Every quoted figure
in the prose is recomputed from the tools. Three prose guards and the axiom gate
are each verified by injecting the failure they claim to catch.

The strongest result is `gridcert`: kernel-checked N-1 thermal screening over a
box of operating points rather than sampled points, with sensitivity rows
re-derived from the network equations rather than trusted.

## What remains blocked, and why

**Real data.** Three of five tools ship synthetic inputs. Marginal emissions data
is reachable but licensed such that bundling it is inappropriate, so it was
deliberately not used rather than quietly used. Utility network models are not
public, and the maintainer's employer access is precisely the access that must
not be used here. The unblock is the MATPOWER importer, which is the top open
issue; IEEE test cases are permissively licensed and reachable today.

**Scale.** Every check is `decide` on integer arithmetic and kernel reduction has
a performance cliff whose location is unknown. Five buses is comfortable, 118 is
untested.

**The `q^(2k)` step in `lyapcert`**, the one place a step is stated in a doc
comment rather than mechanized. Closing it needs rational arithmetic.

**AC power flow**, which is where the dependency-free approach genuinely stops
being right and mathlib becomes the correct tool.

Full detail in [LIMITATIONS.md](LIMITATIONS.md).

## How to check any of this yourself

```bash
git clone https://github.com/ASM-21/plumbcert && cd plumbcert
./scripts/verify-all.sh          # proofs, axiom audit, certificates, prose guards
python3 scripts/mutate.py --full # every certificate constant, both directions
./scripts/provenance.sh          # commit, environment, input digests
```

To run the headline tool on a network of your own, which is the most useful
thing anyone could do with this:

```bash
cd gridcert/python
python3 -m gridcert --template mine.json   # then fill in your buses and lines
python3 -m gridcert mine.json
```

Corrections, especially to [RELATED-WORK.md](RELATED-WORK.md), are welcome. The
claims most vulnerable to a citation I missed are named at the end of that file.
