#set document(title: "A sharp Fibonacci recurrence for dyadic counts of OEIS A403651", author: "Duowen Pan")
#let ink = rgb("#163f56")
#set page(paper: "a4", margin: (x: 26mm, top: 26mm, bottom: 25mm),
  header: context {set text(size: 9pt, fill: ink, font: "Libertinus Sans")
  [DUOWEN PAN #h(1fr) A403651  /  RESEARCH NOTE]
  v(3pt)
  line(length: 100%, stroke: 0.55pt + ink)},
  footer: context {set text(size: 9pt,fill: ink,font: "Libertinus Sans")
  [Preprint  ·  26 December 2026 #h(1fr) #counter(page).display("1") / 4]})
#set text(font: "Libertinus Serif", size: 11.5pt, lang: "en")
#set par(justify: true,leading: 0.64em)
#set heading(numbering:"1.")
#show heading.where(level: 1): set text(size:16pt,fill:ink)
#show link: set text(fill:ink)
#let label(t) = text(weight:"bold", fill:ink)[#t]
#let repo = "https://github.com/sefvcf/a403651-dyadic-counts/tree/e3a9ae5008f2b8c0aab2b1a4d73858257968bb95"
#align(center)[
#text(22pt, weight:"bold",fill:ink)[A sharp Fibonacci recurrence for\
dyadic counts of OEIS A403651]
#v(4pt)
#text(13pt)[Duowen Pan (#text(font:"SimSun")[潘铎文])]
]
#v(4pt)
#block(inset:(x:11pt,y:9pt),fill:rgb("#eff5f7"),width:100%)[
#label[Abstract.] For a greedy sequence of Hoang Xuan Thanh, we prove that the discrepancy from density $3/4$ at every cutoff $c 2^m$ satisfies the Fibonacci recurrence from $m=6$ onwards. The threshold is optimal uniformly in the positive integer $c$. We obtain the exact count at multiplier 12 for every $m>=0$. The proof uses a six-bit state and an exhaustive check of one identity on 64 inputs. A standalone Lean 4 file verifies the argument from the sequence definition.
]
= The counting problem

Let $S$ be the range of the lexicographically earliest increasing sequence of positive integers beginning with $1,2$ in which no term equals $2(z+y-x)$ for any three consecutive terms $x<y<z$. This is Thanh's A403651 [1]. The first terms are
$ 1,2,3,4,5,6,7,9,11,13,15,17,18,19,21,22,23,24,25,dots $
Use the strict cutoff $C(N)=abs({x in S : x<N})$ and set $F_0=0$, $F_1=1$, $F_(j+2)=F_(j+1)+F_j$. For $c>=1$ and $m>=2$, both integers, put
$ D_c(m) = C(c 2^m) - 3c 2^(m-2). $

#label[Theorem 1.] For all $c>=1$ and $m>=6$,
$ D_c(m+2) = D_c(m+1) + D_c(m). $
No smaller uniform starting index works. In particular, if $a=C(64c)-48c$ and $b=C(128c)-96c$, then for every $m>=6$,
$ C(c 2^m) = 3c 2^(m-2) + (13b-21a)F_m + (13a-8b) F_(m+1). $

#label[Context.] Thanh [2] obtains $C(100 dot 2^j)=75 dot 2^j-F_(j+3)$ using a finite-state computation. A fixed starting distribution suffices there. To vary the multiplier we verify an identity for every state, then handle prefixes that begin before the state description applies. Section 4 explains the short connection with Thanh's code.

#label[Example.] At $c=1$, the initial discrepancies $a=b=-2$ give $D_1(m)=16 F_m-10 F_(m+1)$ for $m>=6$. Thus $C(256)=192-4=188$. At $c=12$ we give a stronger statement in Section 3, valid from $m=0$.
#pagebreak()
= A local rule on the even integers

Scanning integers in order, retain a candidate exactly when no earlier consecutive triple forbids it. Indeed $2(z+y-x)>z$, so future triples cannot rule out a retained candidate. Every odd number is retained, hence every finite greedy prefix extends indefinitely. At the first difference from any other legal enumeration, the greedy choice is smaller. This proves existence and lexicographic minimality.

Write $b_i=bold(1)_(2i in S)$ for $i>=0$, including $b_0=0$. Then $b_1=b_2=b_3=1$. Define the Boolean functions
$ E(x,y)=not (x or y), quad O(x,y,z)=(x or y) and not (y and z). $

#label[Lemma 2.] For every $i>=0$,
$ b_(2i+4)=E(b_i,b_(i+1)), quad b_(2i+5)=O(b_i,b_(i+1),b_(i+2)). $

_Proof._ A triple excludes $2t$ precisely when $z+(y-x)=t$. Both gaps are either 1 or 2 since every odd integer is retained. For $t>=6$ let $a,b,c,d,e,f$ denote the membership bits at $t-1,dots,t-6$, respectively. The four possibilities give the following tests. Juxtaposition means conjunction and a bar means negation.

#align(center,table(columns:3,align:center,stroke:none,inset:(x:11pt,y:4pt),
table.hline(stroke:0.7pt+ink),
[$(y-x,z-y)$],[$(x,y,z)$],[Exclusion test],table.hline(stroke:0.4pt+ink),
[$(1,1)$],[$(t-3,t-2,t-1)$],[$a b c$],
[$(1,2)$],[$(t-4,t-3,t-1)$],[$a overline(b) c d$],
[$(2,1)$],[$(t-5,t-3,t-2)$],[$b c overline(d) e$],
[$(2,2)$],[$(t-6,t-4,t-2)$],[$b overline(c) d overline(e) f$],
table.hline(stroke:0.7pt+ink)))
Negate the disjunction and substitute 1 for bits at odd positions. Taking $t=2i+4$ or $2i+5$ gives the asserted rules. For $t=4,5$, the triples $(1,2,3)$ and $(2,3,4)$ exclude 8 and 10, as required. $square$

#label[Block weights.] Put $P(n)=sum_(0<=i<n)(1-2b_i)$. Counting odd and even integers separately gives $2 C(2n)+P(n)=3n$. For $i>=6$ let $s_i=(b_(i-5),dots,b_i)$. Write $E_(a b)=E(a,b)$ and similarly for $O$. By Lemma 2 the states at $2i,2i+1$ are the first and last six bits, respectively, of
$ (O_(a b c), E_(b c), O_(b c d), E_(c d), O_(c d e), E_(d e), O_(d e f)) $
when $s_i=(a,b,c,d,e,f)$. Call these maps $L,R$. Define
$ W_0(s)=1-2f, quad W_(q+1)(s)=W_q(L s)+W_q(R s). $
Splitting each block in half proves by induction that for $i>=6$,
$ P((i+1)2^q)-P(i 2^q)=W_q(s_i). $
#pagebreak()
= Proof of the uniform recurrence

#label[Finite certificate.] For every six-bit state $s$ we have
$ W_7(s)=W_6(s)+W_5(s). $
The full check can be reproduced with the following pseudocode. Each row is indexed by the same 64 binary words.
#block(fill:rgb("#eff5f7"),inset:9pt,width:100%)[#text(size:9.5pt)[```
for s in all six-bit words: W[0,s] = 1 - 2 * last(s)
for q = 0,...,6:
    for s in all six-bit words:
        W[q+1,s] = W[q,L(s)] + W[q,R(s)]
for s in all six-bit words: assert W[7,s] == W[6,s] + W[5,s]
```]]
The Lean theorem #raw("cert") checks this identity by cases. Adding the identities for $L s$ and $R s$ extends the recurrence to all $q>=5$ by induction.

#label[Initial prefix.] The six states $s_6,dots,s_11$ obtained from Lemma 2 are
#align(center)[#raw("111000   110000   100000   000001   000010   000101")]

Let $T_q=sum_(i=6)^11 W_q(s_i)$. Direct evaluation gives $T_0,dots,T_6=2,0,2,2,4,6,10$. Thus $T_(q+2)=T_(q+1)+T_q$ also for $0<=q<5$. The initial values give $T_q=2(F_(q+1)-F_q)$. Since $P(6)=0$, summing the consecutive blocks gives
$ P(6 dot 2^q)=2F_q, quad C(12 dot 2^q)=9 dot 2^q-F_q $
for every $q>=0$. This proves the exact conjecture recorded in [1].

#label[Changing the multiplier.] Write $cal(R)(c,q)$ for the equality
$ P(c 2^(q+2))=P(c 2^(q+1))+P(c 2^q). $
For $c>=6$ and $q>=5$ it follows by adding the block identities for $6<=i<c$ to the initial prefix. For $c<6$ at $q=5$, Lemma 2 gives the following boundary data.
#align(center,table(columns:6,stroke:none,align:center,inset:(x:11pt,y:3pt),
table.hline(stroke:0.6pt+ink),[$c$],[1],[2],[3],[4],[5],table.hline(stroke:0.4pt+ink),
[$P(32c)$],[4],[4],[6],[8],[8],
[$P(64c)$],[4],[8],[10],[12],[12],
[$P(128c)$],[8],[12],[16],[20],[20],table.hline(stroke:0.6pt+ink)))

This establishes $cal(R)(c,5)$ for every positive $c$. Since $cal(R)(c,q+1)$ is $cal(R)(2c,q)$, induction gives $cal(R)(c,q)$ for all $q>=5$. Now $2 D_c(m)=-P(c 2^(m-1))$, proving the recurrence in Theorem 1.
#pagebreak()
#label[Coefficients and sharpness.] At $m=6,7$ the coefficients $u,v$ in $D_c(m)=u F_m+v F_(m+1)$ solve
$ 8u+13v=a, quad 13u+21v=b. $
The determinant is $-1$, so $u=13b-21a$ and $v=13a-8b$ are the unique solution and are integers. The recurrence proves the formula for every $m>=6$. For $c=1$, direct evaluation gives $C(32)=23$, $C(64)=46$, $C(128)=94$. The discrepancies $-1,-2,-2$ violate the recurrence at $m=5$. This proves sharpness. $square$

= Prior computation and verification

Thanh's source archive [2] provides a second way to find the block identity. Let $M$ be the child-count matrix called #raw("A") in #raw("ext222.py"), and let $d$ be the column of membership deviations from the indicator of integers not divisible by four. The source tracks a distribution of states initialized on $[50,100)$. A recurrence for that distribution alone need not hold for other starting distributions.

Instead, test the output at each state. In the 120-state model, the numbers of nonzero coordinates of $M^q(M^2-M-I)d$ for $q=0,dots,6$ are
$ 30, quad 22, quad 29, quad 28, quad 19, quad 17, quad 0. $
The last zero persists under multiplication by $M$. This short additional computation explains the close relation to [2]. The six-bit proof above verifies the transitions directly and handles the initial prefix separately.

#label[Formal verification.] The standalone source [3] runs with #raw("lean A403651.lean") under Lean 4.8.0. The theorems #raw("original") and #raw("unique_original") treat existence and uniqueness. The terms #raw("oeis_statement"), #raw("external_check") and #raw("sharp") cover the special case, the general formula and its optimality. Their proof development uses no external numerical oracle. The accompanying scripts are optional cross-checks.

#label[AI disclosure.] OpenAI Codex performed the mathematical exploration, generated the proof and manuscript, and ran the Lean and numerical checks. The note makes no claim of priority. It has not been peer reviewed.

#v(4pt)
#label[References]
#set text(size:10pt)
#block(inset:(left:18pt))[
#h(-18pt)\[1\]  H. X. Thanh, #link("https://oeis.org/A403651")[OEIS A403651], _The On-Line Encyclopedia of Integer Sequences_, December 2026.

#h(-18pt)\[2\]  H. X. Thanh, _Greedy sequences avoiding linear expressions_, v2.1, Zenodo, 2026. #link("https://doi.org/10.5281/zenodo.25410610")[doi:10.5281/zenodo.25410610]. See the transient spectrum of $(-2,2,2)$ and the accompanying source archive.

#h(-18pt)\[3\]  D. Pan, #link(repo)[Lean 4 proof and verification scripts for A403651], GitHub repository #raw("sefvcf/a403651-dyadic-counts"), commit #raw("e3a9ae5"), 26 December 2026.
]
