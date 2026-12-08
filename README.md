# The Pythagorean Theorem in Lean 4, explained for humans

This repository proves the Pythagorean theorem in Lean 4 and explains the proof
in plain English. The Lean code is in
[`PythagorasLean/Basic.lean`](PythagorasLean/Basic.lean). Everything below maps
onto that file, step by step.

The theorem, in words: in a right triangle, the square of the hypotenuse (the
side opposite the right angle) equals the sum of the squares of the two legs.
If the legs have lengths `a` and `b` and the hypotenuse has length `c`, then
`a^2 + b^2 = c^2`.

## Versions and how to check the proof

- Lean: leanprover/lean4 v4.36.0 (see `lean-toolchain`)
- Mathlib: v4.36.0 (pinned in `lakefile.lean` and `lake-manifest.json`)

To check the proof yourself:

```bash
git clone <this repository>
cd <repository directory>
lake exe cache get   # downloads prebuilt Mathlib binaries, optional but fast
lake build
```

`lake build` compiles the file. If it finishes with no errors, the proofs are
correct: Lean's kernel has rechecked every step. At the end of the file, three
`#print axioms` commands ask Lean to list the axioms each proof depends on.
The output lists only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). There is no `sorryAx`, which is the marker
an unfinished proof would leave, and no custom axioms were introduced.

## The three statements we prove

The file proves the theorem three times, in three dialects, because each one
makes a different idea visible.

1. `pythagoras_vectors`: the vector version. In any real inner product space,
   if `u` and `v` are perpendicular, then `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`.
   Here `‖u‖` is the length of the vector `u`, and `⟪u, v⟫_ℝ` is the inner
   product (dot product) of `u` and `v`.
2. `pythagoras_coordinates`: the coordinate version. Given a right angle at
   `A = (ax, ay)` and other corners `B = (bx, byy)` and `C = (cx, cy)`, the
   squared distance from `B` to `C` equals the sum of the squared leg lengths.
   This is the version closest to high-school analytic geometry.
3. `pythagoras_euclidean`: the plane version, stated with `dist` between
   points of `EuclideanSpace ℝ (Fin 2)`, Mathlib's model of the Euclidean
   plane. This is the school statement almost word for word.

A tiny `example` at the end checks the classic 3-4-5 triangle:
`3^2 + 4^2 = 5^2`, by `norm_num`.

## Walkthrough: the vector proof, step by step

The whole proof rests on one fact from the geometry of dot products: the
squared length of a vector is its dot product with itself. In symbols,
`‖w‖^2 = ⟪w, w⟫`. If you remember the coordinate formula
`‖w‖^2 = w1^2 + w2^2` and `⟪w, w⟫ = w1*w1 + w2*w2`, you can see why: they are
the same sum. The proof then has four steps.

**Step 1: turn the squared hypotenuse into a dot product.**
The goal is about `‖u + v‖ ^ 2`. The lemma `real_inner_self_eq_norm_sq` says
`⟪w, w⟫_ℝ = ‖w‖ ^ 2` for any vector `w`. We use it backwards (`.symm`) with
`w = u + v` to rewrite the goal's left side as `⟪u + v, u + v⟫_ℝ`. Nothing
has been proved yet; we have only changed the language from lengths to dot
products, because dot products are easier to expand.

**Step 2: expand the dot product of a sum with a sum.**
Just as `(a + b) * (a + b)` expands to `a*a + a*b + b*a + b*b`, the dot
product `⟪u + v, u + v⟫` expands into four pieces:
`⟪u, u⟫ + ⟪u, v⟫ + ⟪v, u⟫ + ⟪v, v⟫`. The two lemmas `inner_add_left` and
`inner_add_right` say the dot product distributes over addition on each side,
and `rw` applies them. The `ring` tactic then tidies the result into the
claimed order. This expansion is the heart of the proof: it is where the
right angle will enter.

**Step 3: the cross terms vanish.**
The middle two pieces, `⟪u, v⟫` and `⟪v, u⟫`, are the cross terms. Our
hypothesis `h` says `⟪u, v⟫_ℝ = 0`: that is exactly what "perpendicular"
means in dot product language. The other cross term is the same number with
the factors swapped, and `real_inner_comm` says swapping changes nothing, so
`⟪v, u⟫_ℝ = 0` as well. Geometrically, the cross terms measure how much the
two legs lean into each other. A right angle means they do not lean at all,
and that is precisely why the theorem holds only for right triangles.

**Step 4: turn the survivors back into squared lengths.**
After substitution, only `⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ` remains. Applying
`real_inner_self_eq_norm_sq` forwards turns each piece back into a squared
length, giving `‖u‖ ^ 2 + ‖v‖ ^ 2`. A final `ring` removes the zeros and
closes the goal. QED.

Notice what the proof does not do: it never mentions coordinates, angles in
degrees, or similar triangles. The entire content of Pythagoras, in this
dialect, is "expand the square, and let perpendicularity kill the cross
terms". That is also why the theorem generalizes: it holds in any number of
dimensions, and in any space with a dot product, not just the plane.

## Walkthrough: the coordinate proof

The coordinate version is the same idea with the dot product written out in
numbers. The hypothesis
`(bx - ax) * (cx - ax) + (byy - ay) * (cy - ay) = 0` is the dot product of the
two leg vectors `B - A` and `C - A`, set to zero: the right angle condition.
The proof expands the squared hypotenuse distance
`(bx - cx)^2 + (byy - cy)^2` by pure algebra. The `ring` tactic verifies the
key identity:

```
(bx - cx)^2 + (byy - cy)^2
  = ((bx - ax)^2 + (byy - ay)^2) + ((cx - ax)^2 + (cy - ay)^2)
    - 2 * ((bx - ax) * (cx - ax) + (byy - ay) * (cy - ay))
```

Read it as: hypotenuse squared = leg squared + leg squared, minus twice the
dot product of the legs. The subtracted piece is the cross term from Step 2
above, now visible as ordinary arithmetic. The hypothesis says that dot
product is zero, so `rw [expand, h]` deletes the correction and `ring`
finishes. If the angle at `A` were not a right angle, the correction term
would survive, and you would be looking at the law of cosines instead:
Pythagoras is the special case where the cosine term vanishes.

## Walkthrough: the plane proof

The third theorem translates the vector result into the language of points
and distances. `dist_eq_norm` rewrites each distance as the length of a
displacement vector: `dist B C = ‖B - C‖`, and so on. The hypotenuse
displacement splits as `B - C = (B - A) + (-(C - A))`: go from `C` back to
`A`, then from `A` to `B`. The negated leg `-(C - A)` is still perpendicular
to `B - A` (negating a vector negates its dot products, and zero stays zero),
and `norm_neg` says it has the same length. So the vector theorem applies
directly, and the statement about `dist` follows. No new geometry happens
here; the work is translation, which is a large part of real formalization.

## A beginner's guide to how Lean works

### What a proof assistant is

A proof assistant is a computer program that checks mathematical proofs with
the same pedantic care a very strict referee would, except it never gets
tired and never skims. You write definitions and proofs in a formal language;
the program verifies that every step follows from the previous ones by the
rules of logic. If any step is wrong, missing, or hand-wavy, the program
refuses to accept the proof. The guarantee is strong: a proof that Lean
accepts cannot contain a gap, because the final check is performed by a small,
carefully audited core program called the kernel (more on that below).

This is different from asking a calculator or a computer algebra system for an
answer. Those tools compute results. A proof assistant certifies reasoning:
the output is not just an answer, but a proof object that can be rechecked
independently, forever, by anyone with the software.

### Types and propositions

Lean is built on type theory. Every expression has a type: `3` has type `ℕ`
(natural numbers), `(3 : ℝ)` has type `ℝ` (real numbers), and `u + v` has the
same type as `u` and `v`. The twist that makes Lean a proof assistant is that
propositions are also types. The statement `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`
is a proposition, and a proof of it is a term whose type is that proposition.
Proving a theorem means constructing such a term. "For all" statements become
functions: a proof of "for every vector `u`, P u" is a function that takes a
vector and returns a proof of `P u`. This identification of proofs with
programs is called the Curry-Howard correspondence, and it is why Lean is
simultaneously a programming language and a proof system.

In our file, the line

```lean
theorem pythagoras_vectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
```

reads as: for any type `E` equipped with a norm and a real inner product
structure, for any vectors `u` and `v` in `E`, given a proof `h` that their
inner product is zero, here is a proof that the squared lengths add up. The
square brackets ask Lean to find the norm and inner product structure
automatically; this mechanism is called typeclass inference.

### Tactics

Writing proof terms by hand would be painful, so Lean proofs are usually
written with tactics: commands that transform the goal step by step. After
`:= by`, each line is a tactic. The ones used in this file:

- `have step1 : ... := ...` states and proves an intermediate claim, then
  names it so later lines can use it. This mirrors the "Step 1, Step 2"
  structure of a human proof.
- `rw [lemma]` rewrites the goal using an equation, replacing the left side
  of the equation by its right side everywhere it appears.
- `exact h` closes the goal by handing over a term `h` whose type is exactly
  the goal.
- `ring` proves identities in commutative rings by normalizing both sides to
  a canonical form and comparing. It is the workhorse for "this is just
  algebra" steps, like the coordinate expansion.
- `simp [h]` simplifies the goal using a set of rewrite rules plus the given
  hypothesis.
- `abel` solves equations in additive commutative groups; we use it to show
  `B - C = (B - A) + (-(C - A))`, which is bookkeeping about displacements.
- `norm_num` evaluates concrete numerical goals, like `3^2 + 4^2 = 5^2`.

Tactics are not trusted. Each tactic ultimately produces a proof term, and
that term is what gets checked. A buggy or overly clever tactic cannot sneak
a false theorem past the kernel; at worst it fails to produce a term.

### The kernel

When you run `lake build`, elaboration turns your tactic script into a proof
term, and then the kernel rechecks that term from scratch against the
definitions and axioms. The kernel is deliberately small, a few thousand
lines, so that it can be audited and trusted. Everything else, the tactic
framework, the elaborator, the libraries, sits outside the trusted base: if
any of it misbehaves, the kernel still rejects a bad proof. This design is
called the de Bruijn criterion, and it is the reason a Lean proof carries
more weight than a long computation in a general-purpose language.

The `#print axioms` commands at the end of our file make the trust boundary
explicit. Lean's logic rests on three standard axioms: `propext`
(propositions that imply each other are equal), `Classical.choice` (from a
proof that something exists, one may choose such a thing), and `Quot.sound`
(quotients respect their defining relation). A proof that used `sorry`, the
"trust me" placeholder, would list `sorryAx` here. Ours does not.

### What Mathlib is

Mathlib is the large community library of formalized mathematics for Lean: at
the time of writing it contains well over a million lines covering algebra,
analysis, geometry, number theory, topology, and more, all checked by the
kernel. When our proof writes `real_inner_self_eq_norm_sq` or
`EuclideanSpace ℝ (Fin 2)`, it is using Mathlib's definitions and lemmas. The
point of a library like this is leverage: nobody should re-prove that inner
products distribute over addition. Instead, the human effort goes into
assembling the right lemmas in the right order, which is exactly the four
steps of the vector proof above. Mathlib also fixes conventions: for
instance, the notation `⟪u, v⟫_ℝ` and the name `dist_eq_norm` are Mathlib's,
so a reader who knows the library can navigate the proof quickly.

## Where Lean is used beyond this theorem

**Research mathematics.** Formalization has become a serious tool in
research. The Liquid Tensor Experiment (2021) verified a difficult theorem
from condensed mathematics in Lean, at the request of the mathematician Peter
Scholze, who wanted machine-checked certainty about a proof whose human
verification was proving hard. Large projects now formalize areas such as
Fermat's Last Theorem (an ongoing multi-year effort), the polynomial
Freiman-Ruzsa conjecture (formalized in Lean within weeks of its human proof
in 2023), and substantial parts of algebraic geometry and homotopy theory.
Formalization also feeds back into the mathematics: libraries force precise
statements, and the process regularly exposes hidden assumptions in
textbook proofs.

**Software and hardware verification.** The same kernel-checked guarantee
applies to programs. Lean is used to verify compilers, cryptographic
primitives, and systems code: for example, the Cedar authorization language
(used in Amazon Verified Permissions) has a formally verified core developed
with Lean, and the seL4 microkernel, though verified in Isabelle, shows the
industrial pattern that Lean projects follow. In hardware, proof assistants
verify floating-point units and instruction set models, where a single wrong
bit can cost hundreds of millions of dollars, as the 1994 Pentium FDIV bug
demonstrated.

**Cryptography.** Modern cryptography depends on proofs that protocols are
secure and implementations match specifications. Proof assistants verify both
the mathematics (for example, that a signature scheme reduces to a hard
problem) and the code (that an implementation of elliptic-curve arithmetic
computes what the specification says, with no timing side channels). Lean
projects verify components of cryptographic libraries and zero-knowledge proof
systems, where a subtle bug can silently destroy the security guarantee.

**AI theorem proving.** Lean is the main arena for AI systems that prove
mathematics, because the kernel provides a perfect, automatic reward signal:
a proposed proof either checks or it does not. Systems such as AlphaProof
(DeepMind, 2024, silver-medal level at the International Mathematical
Olympiad in combination with AlphaGeometry) search for Lean proofs, and
research groups train models on Mathlib's large corpus of human proofs. The
interaction runs both ways: AI tools now suggest tactic steps inside Lean
editors, and human formalizers use them to discharge routine goals.

**Teaching.** Lean is used in university courses to teach proof writing: the
machine gives immediate, unambiguous feedback on whether a step is valid,
which is hard for an instructor to provide to hundreds of students at once.
Textbooks such as "Mathematics in Lean" teach undergraduate analysis and
algebra through formalization, and the same files students read are the ones
the kernel checks, so examples cannot silently rot. The Pythagorean theorem
is a typical early exercise precisely because, as this repository shows, the
formal proof is short once the right language (inner products) is in place,
and the formalization itself teaches why the right angle matters.

## License

MIT. The proof and explanations are original to this repository.
