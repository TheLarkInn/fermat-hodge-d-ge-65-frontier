/* The Hodge Conjecture for Fermat varieties, beyond degree 65.
   Five canvases in plain Canvas 2D. Every number shown is either quoted from
   the paper or recomputed here from the same residue tuples. */
(function () {
'use strict';

/* ------------------------------------------------------------------ */
/* Arithmetic                                                           */
/* ------------------------------------------------------------------ */

const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return a; };
const mod = (a, m) => ((a % m) + m) % m;

function factor(n) {
  const out = [];
  for (let p = 2; p * p <= n; p++) {
    let e = 0;
    while (n % p === 0) { n /= p; e++; }
    if (e) out.push([p, e]);
  }
  if (n > 1) out.push([n, 1]);
  return out;
}

/* Elements of {4} and the odd primes that divide d. Their product is core(d). */
function coreParts(d) {
  const odd = factor(d).map(f => f[0]).filter(p => p !== 2);
  return d % 4 === 0 ? [4, ...odd] : odd;
}

const product = xs => xs.reduce((a, b) => a * b, 1);

/* Every generator q in Q dividing d is an even subset (size >= 2) of the core. */
function generatorsDividing(d) {
  const parts = coreParts(d), out = [];
  for (let s = 0; s < 1 << parts.length; s++) {
    const pick = parts.filter((_, i) => s >> i & 1);
    if (pick.length >= 2 && pick.length % 2 === 0) out.push(product(pick));
  }
  return out.sort((a, b) => a - b);
}

function degreeInfo(d) {
  const parts = coreParts(d), gens = generatorsDividing(d);
  const open = gens.filter(q => q >= 65);
  const isGen = gens.includes(d);
  return {
    d, parts, gens, open, isGen,
    core: product(parts),
    kind: d === 420 ? 'gold' : !open.length ? 'closed' : isGen ? 'gen' : 'inherited'
  };
}

/* Centred sawtooth: g(0) = 0, g(x) = 2x - m. */
const saw = (m, x) => { x = mod(x, m); return x === 0 ? 0 : 2 * x - m; };
const units = m => { const u = []; for (let t = 1; t < m; t++) if (gcd(t, m) === 1) u.push(t); return u; };
const isHodge = (m, w) => units(m).every(t => w.reduce((s, a) => s + saw(m, t * a), 0) === 0);

/* Hodge weight of sector k for a residue tuple; null when a coordinate dies. */
function weight(d, tuple, shift, k) {
  let sum = 0;
  for (const a of tuple) { const r = k * a % d; if (!r) return null; sum += r; }
  return sum / d - 1 - shift;
}
/* Middle Hodge row of a quotient given by factors [[tuple, shift], ...]. */
function hodgeRow(d, factors, dim, primitive) {
  const row = new Array(dim + 1).fill(0);
  for (let k = 1; k < d; k++) {
    if (primitive && gcd(k, d) !== 1) continue;
    let w = 0;
    for (const [t, s] of factors) { const x = weight(d, t, s, k); if (x === null) { w = null; break; } w += x; }
    if (w !== null) row[w]++;
  }
  return row;
}

function legendre(a, p) {
  a = mod(a, p);
  let r = 1, b = a, e = a ? (p - 1) / 2 : 0;
  while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; }
  return a ? (r === 1 ? 1 : -1) : 0;
}

/* The symmetric class of degree q = r p, oriented by reciprocity. */
function rpClass(p1, p2) {
  const [r, p] = legendre(p1, p2) === 1 ? [p1, p2] : [p2, p1];
  const q = r * p, support = [], stab = [];
  for (let a = 0; a < q; a++) {
    const x = legendre(a, r), y = legendre(a, p);
    if (x === 1 && y !== -1) support.push(a);
    if (x === 1 && y === 1) stab.push(a);
  }
  return { r, p, q, support, stab };
}
function cyclesOf(cls, u) {
  const seen = new Set(), out = [];
  for (const a of cls.support) {
    if (seen.has(a)) continue;
    const c = []; let x = a;
    while (!seen.has(x)) { seen.add(x); c.push(x); x = x * u % cls.q; }
    out.push(c);
  }
  return out.sort((a, b) => b.length - a.length);
}
function orderOf(u, q) { let k = 1, x = u % q; while (x !== 1) { x = x * u % q; k++; } return k; }

/* Shortest effective classes w in B_m outside K_m + D_m, each with an explicit
   identity 2w = sum of Kubert relations (K, l, b) and negation pairs (D, a). */
const TORSION = {
  12: { w: [1, 8, 9], M: 4, dec: [['K', 2, 1, 1], ['K', 2, 2, 1], ['K', 3, 3, -1], ['D', 1, 0, 1], ['D', 3, 0, 1], ['D', 4, 0, 1]] },
  15: { w: [1, 6, 10, 13], M: 5, dec: [['K', 3, 1, 1], ['K', 3, 3, 1], ['K', 5, 2, -1], ['D', 1, 0, 1], ['D', 2, 0, 1], ['D', 5, 0, 1], ['D', 6, 0, 1]] },
  20: { w: [1, 12, 17], M: 4, dec: [['K', 2, 3, -1], ['K', 2, 6, -1], ['K', 2, 8, -1], ['K', 2, 9, -1], ['K', 5, 1, 1], ['D', 1, 0, 1], ['D', 3, 0, 1], ['D', 8, 0, 1]] },
  24: { w: [2, 16, 18], M: 8, dec: [['K', 2, 8, -1], ['K', 2, 10, -1], ['K', 3, 2, 1], ['D', 2, 0, 1], ['D', 6, 0, 1], ['D', 8, 0, 1]] },
  30: { w: [1, 20, 24], M: 10, dec: [['K', 2, 1, 1], ['K', 2, 14, -1], ['K', 3, 2, 1], ['K', 3, 4, 1], ['K', 5, 4, -1], ['D', 1, 0, 1], ['D', 6, 0, 1], ['D', 10, 0, 1]] }
};

function relationVector(m, rel) {
  const v = new Array(m).fill(0);
  if (rel[0] === 'K') {
    const [, l, b] = rel;
    for (let k = 0; k < l; k++) v[mod(b + k * m / l, m)]++;
    v[mod(l * b, m)]--;
  } else { v[rel[1]]++; v[mod(-rel[1], m)]++; }
  return v;
}
function doubled(m) { const v = new Array(m).fill(0); TORSION[m].w.forEach(a => { v[a] += 2; }); return v; }

/* Order the Kubert steps so that intermediate states borrow as little as possible. */
function orderedSteps(m) {
  const { dec } = TORSION[m];
  const K = dec.filter(r => r[0] === 'K'), D = dec.filter(r => r[0] === 'D');
  let best = null;
  (function permute(rest, seq, state, debt) {
    if (best && debt >= best.debt) return;
    if (!rest.length) { best = { debt, seq }; return; }
    rest.forEach((rel, i) => {
      const c = rel[3], v = relationVector(m, rel), s = state.map((x, a) => x - c * v[a]);
      const owe = s.reduce((t, x) => t + Math.max(0, -x), 0);
      permute(rest.filter((_, j) => j !== i), [...seq, rel], s, debt + owe);
    });
  })(K, [], doubled(m), 0);
  return [...best.seq, ...D];
}

const W420 = [43, 48, 76, 87, 161, 163, 183, 188, 196, 227, 303, 316, 349, 401, 409];

const VARIETIES = {
  q69: { tab: 'q = 69', name: 'Fourfold factor for q = 69', d: 138, dim: 4, f: [[[13, 32, 61, 91, 92, 125], 0]], prim: true, wing: 1,
    say: '<b>q = 69.</b> A fourfold factor at d = 138. Among its primitive classes, <b>four</b> have type (3, 1) and four more have type (1, 3). A class of length at least 7 cannot be absorbed by a fourfold, which has 6 residues.' },
  q87: { tab: 'q = 87', name: 'Fourfold factor for q = 87', d: 174, dim: 4, f: [[[11, 60, 64, 77, 149, 161], 0]], prim: true, wing: 1,
    say: '<b>q = 87.</b> At d = 174 there are <b>five</b> primitive classes of type (3, 1) and five of type (1, 3). The obstruction holds for 3p for every prime p ≥ 23 with p ≡ 5 (mod 6).' },
  w76: { tab: 'W₇₆', name: 'Reduced fourfold for q = 76', d: 76, dim: 4, f: [[[35, 47, 71, 75], 0], [[7, 8, 19, 55, 63], 1], [[13, 23, 27, 38, 51], 1]], wing: null,
    say: '<b>W₇₆ = (S₁ × C₁ × C₂)/μ².</b> All 36 classes are of type (2, 2), so the Hodge numbers give no obstruction. The factors nevertheless share 20 pluricanonical characters at m = 2, and eight unit characters lie in the transcendental part of S₁.' },
  a4: { tab: 'A⁴', name: 'Conic bundle for q = 76', d: 76, dim: 4, f: [[[38, 42, 47, 51, 55, 71], 0]], wing: 1, cap: 'cubic fourfold: 1',
    say: '<b>A⁴, q = 76.</b> An explicit conic bundle over P³. It has <b><i>h</i><sup>3,1</sup> = 5</b>. A cubic, Gushel–Mukai or K3<sup>[2]</sup> fourfold has <i>h</i><sup>3,1</sup> = 1, so none of them dominates it.' },
  f65: { tab: 'F₂, q = 65', name: 'Conic bundle for q = 65', d: 130, dim: 4, f: [[[18, 34, 42, 71, 104, 121], 0]], wing: 1, cap: 'cubic fourfold: 1',
    say: '<b>F₂, q = 65.</b> The smallest open degree. Its conic bundle has <b><i>h</i><sup>3,1</sup> = 22</b>. The fourfold of the unbroken (4, 6) join has <i>h</i><sup>4,0</sup> = 2, which excludes every Fano fourfold.' },
  z6: { tab: 'Z⁶, q = 68', name: 'Sixfold for q = 68', d: 204, dim: 6, f: [[[1, 13, 53, 77, 157, 161, 169, 185], 0]], wing: 1,
    say: '<b>Z⁶, q = 68.</b> In dimension six the outermost non-zero type is (5, 1), with <b><i>h</i><sup>5,1</sup> = 11</b>. Smooth quadric-surface bundles over P⁴, quadric-threefold bundles over P³ and intersections of two or three quadrics are excluded.' },
  w65: { tab: 'W₆₅, half-join', name: 'Reduced fourfold for q = 65', d: 130, dim: 4, f: [[[1, 42, 65, 71, 90, 121], 1], [[11, 34, 65, 75, 101, 104], 1]], wing: null,
    say: '<b>W₆₅, half-join.</b> All 48 classes are of type (2, 2). Ten unit characters pair a class of type (2, 0) on one factor with one of type (0, 2) on the other, and every primitive curve factor has simple CM dimension at least 9.' }
};

const SURVEY_FAMILIES = new Set([69, 77, 92, 93, 95, 124, 129, 133, 141, 161, 177, 188]);

if (typeof module !== 'undefined' && module.exports) {
  module.exports = { gcd, factor, coreParts, generatorsDividing, degreeInfo, isHodge, hodgeRow, legendre, rpClass, cyclesOf, orderOf,
    TORSION, relationVector, doubled, orderedSteps, W420, VARIETIES, units, SURVEY_FAMILIES };
}
if (typeof document === 'undefined') return;

/* ------------------------------------------------------------------ */
/* Stage: one canvas, one shared clock                                  */
/* ------------------------------------------------------------------ */

const $ = (s, r) => (r || document).querySelector(s);
const $$ = (s, r) => [...(r || document).querySelectorAll(s)];
const TAU = Math.PI * 2;
const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
const lerp = (a, b, t) => a + (b - a) * t;
const easeOut = t => 1 - Math.pow(1 - clamp(t, 0, 1), 4);
const easeInOut = t => { t = clamp(t, 0, 1); return t * t * t * (t * (6 * t - 15) + 10); };

const INK = [16, 32, 58], SLATE = [59, 74, 98], VERD = [19, 111, 94], VERM = [184, 58, 45], OCHRE = [154, 107, 26];
const VELLUM = [246, 241, 231], DRAFT = [239, 232, 216], NIGHT = [16, 32, 58], FIELD = [15, 90, 77];
const GOLD = [232, 195, 116], VERMSOFT = [243, 160, 143], VERDSOFT = [143, 208, 188];
const rgba = (c, a) => `rgba(${c[0] | 0},${c[1] | 0},${c[2] | 0},${a === undefined ? 1 : a})`;
const mix = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];

const FONT = {
  mono: (s, w) => `${w || 500} ${s}px "IBM Plex Mono", ui-monospace, monospace`,
  text: (s, w) => `${w || 400} ${s}px "Newsreader", Georgia, serif`,
  ital: s => `italic 400 ${s}px "Newsreader", Georgia, serif`,
  disp: (s, w) => `${w || 600} ${s}px "Cormorant Garamond", Georgia, serif`
};

const still = matchMedia('(prefers-reduced-motion: reduce)');
const clock = { paused: still.matches };
const stages = [];
let raf = 0, last = 0;

function tick(now) {
  raf = 0;
  const dt = Math.min(0.05, (now - last) / 1000 || 0.016);
  last = now;
  let again = false;
  for (const s of stages) {
    if (!s.visible || (!s.dirty && !s.more)) continue;
    s.dirty = false;
    s.more = s.paint(dt) === true;
    again = again || s.more || s.dirty;
  }
  if (again) wake();
}
function wake() { if (!raf) { raf = requestAnimationFrame(tick); } }

class Stage {
  constructor(id, draw) {
    this.cv = $(id);
    this.ctx = this.cv.getContext('2d');
    this.draw = draw;
    this.dirty = true; this.more = false; this.visible = false;
    this.w = this.h = 0;
    stages.push(this);
    new ResizeObserver(() => this.fit()).observe(this.cv);
    new IntersectionObserver(es => {
      this.visible = es[es.length - 1].isIntersecting;
      if (this.visible) this.touch();
    }, { rootMargin: '80px' }).observe(this.cv);
  }
  fit() {
    const r = this.cv.getBoundingClientRect(), k = Math.min(2, window.devicePixelRatio || 1);
    if (!r.width || !r.height) return;
    this.w = r.width; this.h = r.height; this.k = k;
    this.cv.width = Math.round(r.width * k); this.cv.height = Math.round(r.height * k);
    this.touch();
  }
  touch() { this.dirty = true; wake(); }
  paint(dt) {
    if (!this.w) return false;
    const c = this.ctx;
    c.setTransform(this.k, 0, 0, this.k, 0, 0);
    c.clearRect(0, 0, this.w, this.h);
    return this.draw(c, this.w, this.h, dt);
  }
  at(e) { const r = this.cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; }
}

function write(c, s, x, y, o) {
  o = o || {};
  c.font = o.font || FONT.text(15);
  c.textAlign = o.align || 'left';
  c.textBaseline = o.base || 'middle';
  if (o.halo) { c.lineJoin = 'round'; c.lineWidth = o.haloWidth || 4; c.strokeStyle = o.halo; c.strokeText(s, x, y); }
  c.fillStyle = o.color || rgba(INK);
  c.fillText(s, x, y);
}
function dot(c, x, y, r, fill, stroke, lw) {
  c.beginPath(); c.arc(x, y, Math.max(0, r), 0, TAU);
  if (fill) { c.fillStyle = fill; c.fill(); }
  if (stroke) { c.strokeStyle = stroke; c.lineWidth = lw || 1.4; c.stroke(); }
}
function line(c, x1, y1, x2, y2, col, lw) {
  c.beginPath(); c.moveTo(x1, y1); c.lineTo(x2, y2); c.strokeStyle = col; c.lineWidth = lw || 1; c.stroke();
}
/* Italicise single-letter variables in generated prose, leaving tags and .m spans alone. */
function vars(s) {
  let mono = 0;
  return s.split(/(<[^>]+>)/).map(part => {
    if (part[0] === '<') { if (/^<span class="m"/.test(part) || mono) mono += part[1] === '/' ? -1 : part.startsWith('<span') || part.startsWith('<sub') || part.startsWith('<sup') ? 1 : 0; return part; }
    return mono ? part : part.replace(/(?<![A-Za-z&;’'.])([dkqrpmwBKDQFSTZW])(?![A-Za-z;'’]|3<)/g, '<i>$1</i>');
  }).join('');
}
function press(group, el) { group.forEach(b => b.setAttribute('aria-pressed', String(b === el))); }
const approach = (a, b, dt, rate) => (clock.paused && still.matches) || Math.abs(a - b) < 0.002 ? b : lerp(a, b, 1 - Math.exp(-dt * rate));

/* ------------------------------------------------------------------ */
/* Plate I. Quadric bundle as a string model                            */
/* Fiber over (s, t):  x^2 + y^2 - z^2 = D(s, t)                        */
/* ------------------------------------------------------------------ */

function fibration() {
  const f = s => 0.55 * (s * s * s - 2.2 * s + 0.5);
  const D = (s, t) => f(s) - t * t;
  const root = (a, b) => { for (let i = 0; i < 50; i++) { const m = (a + b) / 2; (f(a) > 0) === (f(m) > 0) ? a = m : b = m; } return (a + b) / 2; };
  const r1 = root(-2, -1), r2 = root(0, 0.6), r3 = root(1, 2);
  const SX = 2.35, SZ = 1.72;

  const P0 = [-0.86, 0.1], P1 = [0.86, 0.98];
  const path = u => [lerp(P0[0], P1[0], u), lerp(P0[1], P1[1], u)];
  let lo = 0, hi = 1;
  for (let i = 0; i < 50; i++) { const m = (lo + hi) / 2; D(...path(m)) > 0 ? lo = m : hi = m; }
  const NODE = lo, NOTCH = 0.7;
  let END = NODE; while (END < 1 && D(...path(END)) > -0.6) END += 0.005;
  const toPath = x => x <= NOTCH ? x / NOTCH * NODE : NODE + (x - NOTCH) / (1 - NOTCH) * (END - NODE);

  const oval = [], branch = [];
  for (let i = 0; i <= 72; i++) {
    const a = i / 72 * TAU, s = (r1 + r2) / 2 - (r2 - r1) / 2 * Math.cos(a);
    oval.push([s, Math.sign(Math.sin(a)) * Math.sqrt(Math.max(0, f(s)))]);
  }
  for (let i = -36; i <= 36; i++) {
    const t = i / 36 * SZ;
    let a = r3, b = 2.6;
    for (let j = 0; j < 40; j++) { const m = (a + b) / 2; f(m) < t * t ? a = m : b = m; }
    if (a <= SX) branch.push([a, t]);
  }

  const extras = [
    { b: [1.88, -0.12], k: 0.3 },
    { b: [0, -1.22], k: 0.28, node: true },
    { b: [0, 0.94], k: 0.28, node: true },
    { b: [0.46, -0.36], k: 0.31 },
    { b: [-0.5, -1.13], k: 0.31 },
    { b: [-0.95, 1.27], k: 0.3 }
  ];
  extras.filter(e => e.node).forEach(e => { let a = r3, b = 2.6; for (let j = 0; j < 40; j++) { const m = (a + b) / 2; f(m) < e.b[1] * e.b[1] ? a = m : b = m; } e.b[0] = a; });
  extras.forEach(e => { e.d = e.node ? 0 : D(...e.b); });

  const cam = { yaw: -0.5, pitch: 0.46, vy: 0 };
  let spin = 0, auto = true, phase = 0, x = 0.12, drag = null, S = 100, cx = 0, cy = 0;
  const slider = $('#fiber'), out = $('#fiber-out');
  slider.parentElement.style.setProperty('--node', NOTCH);

  function proj(X, Y, Z) {
    const cyw = Math.cos(cam.yaw), syw = Math.sin(cam.yaw), cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch);
    const a = X * cyw + Z * syw, b = -X * syw + Z * cyw;
    const up = Y * cp + b * sp, depth = b * cp - Y * sp, q = 9 / (9 + depth);
    return [cx + a * q * S, cy - up * q * S, depth];
  }
  function trace(c, pts) { c.beginPath(); pts.forEach((p, i) => { const q = proj(p[0], p[1], p[2]); i ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1]); }); }

  function fiber(c, b, d, k, hero) {
    const H = 1, base = 0.1 + k * H, n = hero ? 40 : 18, near = clamp(1 - Math.abs(d) / 0.16, 0, 1);
    const A = mix(VERD, VERM, near), B = mix(INK, VERM, near);
    const at = (px, py, pz) => proj(b[0] + px * k, base + py * k, b[1] + pz * k);
    const lw = hero ? 1.25 : 0.95, gain = hero ? 1 : 0.72;
    const g = proj(b[0], 0, b[1]), mid = at(0, 0, 0);
    c.setLineDash([2, 4]); line(c, g[0], g[1], mid[0], mid[1], rgba(hero ? VERM : INK, hero ? .8 : .35), 1); c.setLineDash([]);
    dot(c, g[0], g[1], hero ? 4 : 2.6, rgba(near > .6 ? VERM : INK));

    const shade = z => clamp(0.62 - (z - mid[2]) * 0.55 / k, 0.2, 1) * gain;
    const seg = (p, q, col) => line(c, p[0], p[1], q[0], q[1], rgba(col, shade((p[2] + q[2]) / 2)), lw);
    const ring = (rad, y, col, w) => {
      let prev = null;
      for (let i = 0; i <= 44; i++) {
        const a = i / 44 * TAU, q = at(rad * Math.cos(a), y, rad * Math.sin(a));
        if (prev) line(c, prev[0], prev[1], q[0], q[1], rgba(col, shade((prev[2] + q[2]) / 2)), w);
        prev = q;
      }
    };
    if (d > -0.004) {
      const w = Math.sqrt(Math.max(0, d)), rim = Math.sqrt(w * w + H * H);
      for (let i = 0; i < n; i++) {
        const a = spin + i / n * TAU, ca = Math.cos(a), sa = Math.sin(a);
        for (const s of [1, -1]) {
          const p = at(w * ca + s * H * sa, -H, w * sa - s * H * ca), m = at(w * ca, 0, w * sa), q = at(w * ca - s * H * sa, H, w * sa + s * H * ca);
          const col = s > 0 ? A : B;
          seg(p, m, col); seg(m, q, col);
        }
      }
      ring(rim, H, B, lw * 1.5); ring(rim, -H, B, lw * 1.5);
      if (w > 0.03) ring(w, 0, A, lw * 1.3);
    } else {
      const g2 = -d, top = Math.sqrt(Math.max(0.0001, H * H - g2));
      for (const s of [1, -1]) {
        for (let i = 0; i < n; i++) {
          const a = spin + i / n * TAU; let prev = at(0, s * Math.sqrt(g2), 0);
          for (let j = 1; j <= 7; j++) {
            const r = top * j / 7, q = at(r * Math.cos(a), s * Math.sqrt(r * r + g2), r * Math.sin(a));
            seg(prev, q, s > 0 ? A : B); prev = q;
          }
        }
        ring(top, s * H, B, lw * 1.5); ring(top * .55, s * Math.sqrt(top * top * .3025 + g2), A, lw);
      }
    }
    if (near > 0.5 && hero) {
      const e = (near - .5) * 2;
      dot(c, mid[0], mid[1], 5.5 * e, rgba(VERM), rgba(VELLUM), 1.5);
      dot(c, mid[0], mid[1], 15 * e, null, rgba(VERM, .55 * e), 1.2);
    } else if (near > .9) dot(c, mid[0], mid[1], 3, rgba(VERM));
  }

  function say(d) {
    const v = Math.abs(d) < 0.006 ? 0 : d, n = (v > 0 ? '+' : v < 0 ? '−' : '') + Math.abs(v).toFixed(2);
    out.innerHTML = v === 0
      ? `<b>Δ = 0.</b> The quadric pinches to a cone with one singular point. Its two families of lines have become one.`
      : v > 0
        ? `<b>Δ = ${n}.</b> A smooth quadric, ruled twice: one family of lines in green, the other in ink.`
        : `<b>Δ = ${n}.</b> Smooth again. Over the real numbers the surface now has two sheets.`;
  }
  let lastSaid = null;

  const stage = new Stage('#cv-fibration', (c, w, h, dt) => {
    const wide = w > 860;
    S = wide ? Math.min(w * 0.114, h * 0.215) : Math.min(w * 0.176, h * 0.24);
    cx = wide ? w * 0.708 : w * 0.5; cy = wide ? h * 0.475 : h * 0.6;
    if (!clock.paused) {
      spin += dt * 0.16;
      if (!drag) cam.yaw += dt * 0.045 + cam.vy;
      cam.vy *= Math.exp(-dt * 4);
      if (auto) { phase += dt / 15; const e = 0.5 - 0.5 * Math.cos(phase * TAU); x = NOTCH * easeInOut(e) * 0.93 + 0.05; if (e > .9) x = lerp(x, NOTCH, easeInOut((e - .9) * 10)); slider.value = Math.round(x * 1000); }
    }
    const u = toPath(x), b = path(u); let d = D(...b);
    if (Math.abs(x - NOTCH) < 0.004) d = 0;
    const key = Math.round(d * 100) + (d === 0 ? 'n' : '');
    if (key !== lastSaid) { lastSaid = key; say(d); }

    /* base plane */
    trace(c, [[-SX, 0, -SZ], [SX, 0, -SZ], [SX, 0, SZ], [-SX, 0, SZ]]); c.closePath();
    c.fillStyle = rgba(DRAFT, .82); c.fill(); c.strokeStyle = rgba(INK, .6); c.lineWidth = 1.1; c.stroke();
    c.lineWidth = .7; c.strokeStyle = rgba(INK, .15);
    for (let i = 1; i < 16; i++) { const s = lerp(-SX, SX, i / 16); trace(c, [[s, 0, -SZ], [s, 0, SZ]]); c.stroke(); }
    for (let i = 1; i < 12; i++) { const t = lerp(-SZ, SZ, i / 12); trace(c, [[-SX, 0, t], [SX, 0, t]]); c.stroke(); }

    /* discriminant curve */
    trace(c, oval.map(p => [p[0], 0, p[1]])); c.closePath(); c.fillStyle = rgba(VERD, .11); c.fill();
    trace(c, [...branch.map(p => [p[0], 0, p[1]]), [SX, 0, SZ], [SX, 0, -SZ]]); c.closePath(); c.fill();
    for (const pts of [oval, branch]) for (const [lw, a] of [[13, .08], [7, .15], [2.4, 1]]) {
      trace(c, pts.map(p => [p[0], 0, p[1]])); c.lineWidth = lw; c.strokeStyle = rgba(VERM, a); c.lineJoin = 'round'; c.stroke();
    }
    /* path of the moving fiber */
    c.setLineDash([5, 5]); trace(c, [[...P0].flatMap((v, i) => i ? [0, v] : [v]), (() => { const e = path(toPath(1)); return [e[0], 0, e[1]]; })()]);
    c.lineWidth = 1.2; c.strokeStyle = rgba(INK, .5); c.stroke(); c.setLineDash([]);

    const all = [...extras.map(e => ({ ...e })), { b, d, k: 0.76, hero: true }];
    all.forEach(e => { e.z = proj(e.b[0], 0, e.b[1])[2]; });
    all.sort((p, q) => q.z - p.z).forEach(e => fiber(c, e.b, e.d, e.k, e.hero));

    const lab = proj(oval[60][0], 0, oval[60][1]), pl = proj(SX, 0, -SZ), pr = proj(-SX, 0, -SZ);
    const big = wide ? 21 : 17;
    write(c, 'Δ = 0', lab[0] - 6, lab[1] + 18, { font: FONT.ital(big), color: rgba(VERM), halo: rgba(DRAFT, .95), haloWidth: 5, align: 'center' });
    const corner = pl[1] > pr[1] ? pl : pr;
    write(c, 'base P', corner[0] + 4, corner[1] + 20, { font: FONT.text(big, 500), color: rgba(INK), halo: rgba(VELLUM, .95), align: 'center' });
    write(c, 'r', corner[0] + 5 + c.measureText('base P').width / 2, corner[1] + 13, { font: FONT.ital(big * .72), color: rgba(INK) });
    return !clock.paused || !!drag;
  });

  const cv = stage.cv;
  cv.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); cam.vy = 0; stage.touch(); });
  cv.addEventListener('pointermove', e => {
    if (!drag) return;
    const dx = e.clientX - drag[0], dy = e.clientY - drag[1];
    cam.yaw += dx * 0.006; cam.pitch = clamp(cam.pitch + dy * 0.004, 0.12, 1.35); cam.vy = clamp(dx * 0.0012, -.02, .02);
    drag = [e.clientX, e.clientY]; stage.touch();
  });
  const drop = () => { drag = null; };
  cv.addEventListener('pointerup', drop); cv.addEventListener('pointercancel', drop);
  cv.addEventListener('keydown', e => {
    const m = { ArrowLeft: [-.12, 0], ArrowRight: [.12, 0], ArrowUp: [0, .08], ArrowDown: [0, -.08] }[e.key];
    if (!m) return;
    e.preventDefault(); cam.yaw += m[0]; cam.pitch = clamp(cam.pitch + m[1], .12, 1.35); stage.touch();
  });
  slider.addEventListener('input', () => {
    auto = false; x = slider.value / 1000;
    if (Math.abs(x - NOTCH) < 0.014) { x = NOTCH; }
    stage.touch();
  });
  let glide = 0;
  $('#to-node').addEventListener('click', () => {
    auto = false; cancelAnimationFrame(glide);
    if (still.matches) { x = NOTCH; slider.value = x * 1000; stage.touch(); return; }
    const from = x, t0 = performance.now();
    (function go(now) {
      const t = clamp((now - t0) / 1300, 0, 1); x = lerp(from, NOTCH, easeInOut(t)); slider.value = Math.round(x * 1000); stage.touch();
      if (t < 1) glide = requestAnimationFrame(go); else x = NOTCH;
    })(t0);
  });
  if (still.matches) { auto = false; x = 0.25; slider.value = 250; }
}

/* ------------------------------------------------------------------ */
/* Plate II. The atlas of degrees, and the subset lattices              */
/* ------------------------------------------------------------------ */

function landscape() {
  const info = {};
  for (let d = 1; d <= 330; d++) info[d] = degreeInfo(d);
  info[420] = degreeInfo(420);
  const tiles = [...Array(330).keys()].map(i => i + 1).concat(420);
  const inherit420 = new Set([12, 15, 20, 21, 28, 35]);

  let filter = 'all', sel = 105, hover = null, link = 0;
  const glow = {}; tiles.forEach(d => { glow[d] = 1; });
  const shows = {
    all: () => true,
    closed: i => i.kind === 'closed',
    open: i => i.d <= 330 && i.kind !== 'closed',
    three: i => i.parts.length === 3,
    q420: i => i.d === 420 || inherit420.has(i.d)
  };

  let geo = { n: 30, t: 20 };
  const cell = d => { const i = d - 1; return [(i % geo.n) * geo.t, Math.floor(i / geo.n) * geo.t]; };

  const map = new Stage('#cv-atlas', (c, w, h, dt) => {
    geo.n = w < 560 ? 15 : 30;
    const rows = 420 / geo.n;
    geo.t = Math.min(w / geo.n, h / rows);
    const { t, n } = geo, pad = Math.max(1, t * 0.055), num = t >= 21;
    let moving = false;

    for (let d = 331; d < 420; d++) { const [x, y] = cell(d); dot(c, x + t / 2, y + t / 2, 1.1, rgba(INK, .3)); }

    for (const d of tiles) {
      const i = info[d], want = shows[filter](i) ? 1 : 0;
      const g = glow[d] = approach(glow[d], want, dt, 7);
      if (g !== want) moving = true;
      const [x, y] = cell(d), a = lerp(.13, 1, g), s = t - 2 * pad, X = x + pad, Y = y + pad;
      let txt = rgba(INK, lerp(.38, 1, g));
      if (i.kind === 'closed') { c.fillStyle = rgba(mix(DRAFT, VERD, .3), a); c.fillRect(X, Y, s, s); }
      else if (i.kind === 'gen') { c.fillStyle = rgba(INK, a); c.fillRect(X, Y, s, s); txt = g > .45 ? rgba(VELLUM) : rgba(INK, .55); }
      else if (i.kind === 'gold') { c.fillStyle = rgba(OCHRE, lerp(.4, 1, g)); c.fillRect(X, Y, s, s); txt = rgba([255, 255, 255]); }
      else {
        c.save(); c.beginPath(); c.rect(X, Y, s, s); c.clip(); c.beginPath();
        for (let k = -s; k < s; k += Math.max(3.2, t / 7)) { c.moveTo(X + k, Y + s); c.lineTo(X + k + s, Y); }
        c.strokeStyle = rgba(INK, .42 * a); c.lineWidth = .8; c.stroke(); c.restore();
        c.strokeStyle = rgba(INK, .8 * a); c.lineWidth = .9; c.strokeRect(X + .5, Y + .5, s - 1, s - 1);
      }
      if (num) write(c, String(d), x + t / 2, y + t / 2 + .5, {
        font: FONT.mono(Math.min(13, t * (d > 99 ? .37 : .42)), 500), align: 'center', color: txt,
        halo: i.kind === 'inherited' ? rgba(DRAFT, .95) : null, haloWidth: 3
      });
      if (filter === 'three' && i.parts.length === 3) {
        const q = t * .16; line(c, X + s - q - 2, Y + 2, X + s - 2, Y + 2 + q, rgba(VERM, g), 1.7); line(c, X + s - 2, Y + 2, X + s - q - 2, Y + 2 + q, rgba(VERM, g), 1.7);
      }
    }

    link = approach(link, filter === 'q420' ? 1 : 0, dt, 3.4);
    if (link > .01) {
      const [gx, gy] = cell(420), tx = gx + t / 2, ty = gy + t / 2;
      for (const q of inherit420) {
        const [x, y] = cell(q), sx = x + t / 2, sy = y + t;
        const mx = lerp(sx, tx, .32), my = lerp(sy, ty, .86);
        c.beginPath(); c.moveTo(sx, sy);
        for (let k = 1; k <= 30 * link; k++) { const u = k / 30, v = 1 - u; c.lineTo(v * v * sx + 2 * u * v * mx + u * u * tx, v * v * sy + 2 * u * v * my + u * u * (ty - t / 2)); }
        c.strokeStyle = rgba(OCHRE, .9); c.lineWidth = 1.4; c.stroke();
      }
      if (link < .995) moving = true;
    }
    const ring = (d, col, lw) => { const [x, y] = cell(d); c.strokeStyle = col; c.lineWidth = lw; c.strokeRect(x + .5, y + .5, t - 1, t - 1); };
    if (hover && hover !== sel) ring(hover, rgba(INK), 1.4);
    { const [x, y] = cell(sel); c.strokeStyle = rgba(VELLUM); c.lineWidth = 5; c.strokeRect(x, y, t, t); ring(sel, rgba(VERM), 2.4); }
    if (t < 21) {
      const d = hover || sel, [x, y] = cell(d);
      write(c, String(d), clamp(x + t / 2, 16, w - 16), y > 20 ? y - 10 : y + t + 11, { font: FONT.mono(14, 500), align: 'center', halo: rgba(DRAFT), haloWidth: 5 });
    }
    return moving;
  });

  const out = $('#deg-out'), input = $('#deg');
  const list = xs => xs.length < 2 ? xs.join('') : xs.slice(0, -1).join(', ') + ' and ' + xs[xs.length - 1];

  function describe(d) {
    const i = info[d], f = factor(d);
    const fac = d === 1 ? '1' : f.map(([p, e]) => p + (e > 1 ? `<sup>${e}</sup>` : '')).join(' · ');
    const head = `<h4>${d}${f.length > 1 || (f[0] && f[0][1] > 1) ? ' = ' + fac : ''}</h4>
      <p>Core <span class="m">${i.core}</span>${i.parts.length ? `, built from {${i.parts.join(', ')}}` : ', with nothing in it'}.</p>`;
    let body;
    if (i.kind === 'gold') body = `<p><span class="tone-gold">A new generator.</span> Its six pairs are all below 65 and closed. The full set {4, 3, 5, 7} is also even and gives a seventh class, not covered by the theorem for d &lt; 65.</p>`;
    else if (i.kind === 'gen') body = `<p><span class="tone-open">Open.</span> ${d} = ${i.parts.join(' · ')} is itself a generator.</p>`
      + (SURVEY_FAMILIES.has(d) ? `<p>It has an even-sign quadric bundle (Plate IV), which carries the class but does not prove it algebraic.</p>` : '');
    else if (i.kind === 'inherited') body = `<p><span class="tone-open">Open, through ${list(i.open)}.</span> The conjecture for ${d} would follow from the conjecture for ${i.open.length > 1 ? 'these generators' : 'this generator'}.</p>`;
    else body = i.gens.length
      ? `<p><span class="tone-closed">Closed.</span> Every generator dividing it is below 65: ${list(i.gens)}.</p>`
      : `<p><span class="tone-closed">Closed.</span> No generator divides it, so relations and negation pairs already account for every Hodge class.</p>`;
    if (i.parts.length === 3) body += `<p>Of the three pairs and one triple, the triple is an odd subset and contributes nothing.</p>`;
    return head + body;
  }

  function show(d) { out.innerHTML = vars(describe(d)); cubes.set(info[d]); }
  function select(d) { sel = d; hover = null; input.value = d; show(d); map.touch(); }
  function setFilter(f) { filter = f; press($$('[data-filter]'), $(`[data-filter="${f}"]`)); map.touch(); }

  const hit = e => {
    const [x, y] = map.at(e), a = Math.floor(x / geo.t), b = Math.floor(y / geo.t);
    const d = b * geo.n + a + 1;
    return a >= 0 && a < geo.n && info[d] ? d : null;
  };
  map.cv.addEventListener('pointermove', e => {
    if (e.pointerType === 'touch') return;
    const d = hit(e); if (d === hover) return;
    hover = d; show(d || sel); map.touch();
  });
  map.cv.addEventListener('pointerleave', () => { if (hover) { hover = null; show(sel); map.touch(); } });
  map.cv.addEventListener('click', e => { const d = hit(e); if (d) select(d); });
  map.cv.addEventListener('keydown', e => {
    const s = { ArrowLeft: -1, ArrowRight: 1, ArrowUp: -geo.n, ArrowDown: geo.n }[e.key];
    if (!s) return;
    e.preventDefault();
    let d = sel === 420 ? (s < 0 ? 330 : 420) : sel + s;
    if (d > 330) d = 420;
    if (d >= 1) select(d);
  });
  input.addEventListener('input', () => {
    const d = +input.value;
    if (info[d]) select(d);
    else out.innerHTML = `<h4>${d || 'No degree'}</h4><p>Outside the computed range. Choose a degree from 1 to 330, or 420.</p>`;
  });
  $$('[data-filter]').forEach(b => b.addEventListener('click', () => { setFilter(b.dataset.filter); if (b.dataset.filter === 'q420') select(420); }));

  const cubes = lattices();
  select(105);
  return { filter: setFilter, deg: v => select(+v) };
}

/* Boolean lattices with the main diagonal upright, so every layer is a size. */
function lattices() {
  const frame = {
    0: [], 1: [[0, 0, 0]], 2: [[1, 0, 0], [-1, 0, 0]],
    3: [0, 1, 2].map(i => [Math.cos(i / 3 * TAU), 0, Math.sin(i / 3 * TAU)]),
    4: [[.94, .12, .33], [-.33, -.3, .9], [-.72, .42, -.55], [.11, -.24, -.96]]
  };
  let left = degreeInfo(105), spin = .5, sweep = 0;
  const right = degreeInfo(420);

  function lattice(c, i, x0, w, h, title) {
    const s = i.parts.length, vecs = frame[s], big = w > 210;
    const cx = x0 + w * .56, top = 40, bot = h - 48, gap = s ? (bot - top) / Math.max(s, 3) : 0;
    const R = Math.min(w * (s === 4 ? .2 : .27), 68), base = s < 3 ? (top + bot) / 2 + gap * s / 2 : bot;
    write(c, title, x0 + w * .56, 13, { font: FONT.disp(big ? 20 : 18, 700), align: 'center' });
    const lvl = sweep * (s + 1.6) - .3, V = [];
    for (let m = 0; m < 1 << s; m++) {
      let x = 0, y = 0, z = 0, k = 0; const pick = [];
      for (let j = 0; j < s; j++) if (m >> j & 1) { x += vecs[j][0]; y += vecs[j][1]; z += vecs[j][2]; k++; pick.push(i.parts[j]); }
      const X = x * Math.cos(spin) + z * Math.sin(spin), Z = -x * Math.sin(spin) + z * Math.cos(spin);
      V.push({ m, k, q: product(pick), x: cx + X * R, y: base - k * gap - y * R * .22 + Z * R * .16, z: Z });
    }
    for (const v of V) for (let j = 0; j < s; j++) if (!(v.m >> j & 1)) {
      const u = V[v.m | 1 << j];
      line(c, v.x, v.y, u.x, u.y, rgba(INK, lerp(.38, .14, clamp((v.z + u.z) / 4 + .5, 0, 1))), 1);
    }
    const names = ['', 'single', 'pairs', 'triple', 'four'];
    for (let k = 1; k <= s; k++) {
      const y = base - k * gap, n = [0, s, s * (s - 1) / 2, s === 4 ? 4 : 1, 1][k], lit = lvl > k;
      const even = k % 2 === 0;
      write(c, (even ? '+' + n : '0'), x0 + 4, y - 6, { font: FONT.mono(14, 500), color: even ? rgba(k === 4 ? OCHRE : VERD, lit ? 1 : .35) : rgba(VERM, lit ? .95 : .35) });
      write(c, k === 1 ? 'singles' : k === 3 && s === 4 ? 'triples' : k === 2 && s === 2 ? 'pair' : names[k], x0 + 4, y + 9, { font: FONT.text(13), color: rgba(SLATE) });
    }
    V.sort((a, b) => b.z - a.z);
    for (const v of V) {
      const lit = clamp((lvl - v.k) * 2.5, 0, 1);
      if (v.k >= 2 && v.k % 2 === 0) {
        const col = v.k === 4 ? OCHRE : v.q < 65 ? VERD : INK;
        dot(c, v.x, v.y, lerp(3.5, v.k === 4 ? 8 : 5.5, lit), rgba(mix(DRAFT, col, lerp(.45, 1, lit))), rgba(col), 1.3);
      } else {
        dot(c, v.x, v.y, 3.4, rgba(DRAFT), rgba(v.k ? mix(INK, VERM, lit) : INK, .85), 1.2);
        if (v.k && lit > .3) { const r = 5 * lit; line(c, v.x - r, v.y - r, v.x + r, v.y + r, rgba(VERM, .9), 1.2); }
      }
    }
    for (const v of V) if (v.k >= 2 && v.k % 2 === 0) {
      const right = v.x >= cx - 2 || v.k === s;
      write(c, String(v.q), v.x + (right ? 9 : -9), v.y - (v.k === s && s > 2 ? 0 : 1), { font: FONT.mono(12.5, 500), align: right ? 'left' : 'right', color: rgba(v.k === 4 ? [126, 85, 16] : INK), halo: rgba(DRAFT, .92), haloWidth: 3.5 });
    }
    const pairs = s * (s - 1) / 2, sum = s < 2 ? '0 classes' : s === 2 ? '1 class' : s === 3 ? '3 + 0 = 3 classes' : '6 + 0 + 1 = 7 classes';
    write(c, sum, x0 + w * .56, h - 11, { font: FONT.mono(big ? 14 : 13, 500), align: 'center', color: rgba(s === 4 ? [126, 85, 16] : INK) });
    return pairs;
  }

  const stage = new Stage('#cv-cubes', (c, w, h, dt) => {
    if (!clock.paused) { spin += dt * .32; sweep = (sweep + dt / 6.5) % 1.35; } else sweep = 1;
    const s = Math.min(1, sweep), keep = sweep; sweep = s;
    const half = w / 2;
    lattice(c, left, 0, half - 10, h, left.d === 420 ? 'Four elements' : `Degree ${left.d}`);
    line(c, half, 6, half, h - 6, rgba(INK, .22), 1);
    if (left.d === 420) lattice(c, degreeInfo(105), half + 10, half - 10, h, 'Degree 105');
    else lattice(c, right, half + 10, half - 10, h, 'Degree 420');
    sweep = keep;
    return !clock.paused;
  });
  return { set: i => { left = i; stage.touch(); } };
}

/* ------------------------------------------------------------------ */
/* Plate III. Two-torsion on the circle, and tower collapse             */
/* ------------------------------------------------------------------ */

function torsion() {
  let m = 12, t = 1, lam = 1, from = 1, turn = 1, doubling = false, state, steps, at = 0, prog = 0, running = false, single = false, rest = 0;
  const say = $('#circle-out'), unitBox = $('#units'), cancelBtn = $('#cancel'), stepBtn = $('#step');

  const pos = (a, scale) => a * scale / m;               /* turns, not radians */
  const set = v => '{' + v.join(', ') + '}';
  const res = a => mod(a * t, m);

  function load(M) {
    m = M; t = 1; lam = from = 1; turn = 1; clear();
    unitBox.innerHTML = '<span class="ctl-name">multiply by</span>' + units(m).map(u => `<button type="button" data-u="${u}" aria-pressed="${u === 1}">${u}</button>`).join('');
    $$('[data-u]', unitBox).forEach(b => b.addEventListener('click', () => {
      if (doubling) clear();
      from = lam; t = +b.dataset.u; turn = still.matches ? 1 : 0; if (turn) lam = t;
      press($$('[data-u]', unitBox), b); tell(); stage.touch();
    }));
    tell(); stage.touch();
  }
  function clear() {
    doubling = running = single = false; at = 0; prog = 0; rest = 0;
    state = new Array(m).fill(0); TORSION[m].w.forEach(a => state[a]++);
    steps = orderedSteps(m);
  }
  const marked = v => v.reduce((s, x, a) => s + (a && a % TORSION[m].M === 0 ? x : 0), 0);

  function tell() { phrase(); say.innerHTML = vars(say.innerHTML); }
  function phrase() {
    const w = TORSION[m].w;
    if (!doubling) {
      say.innerHTML = `<b>w = <span class="m">${set(w.map(res).sort((a, b) => a - b))}</span></b> modulo ${m}. ` +
        (t === 1 ? `The beam is level: the residues average one half of the circle.` : `Multiplied by ${t}, the residues move and the beam is level again.`) +
        ` One residue is ringed, an odd number, so w is not a combination of relations.`;
      return;
    }
    if (at >= steps.length) {
      say.innerHTML = `<b>2[w] = 0.</b> The identity uses ${steps.filter(r => r[0] === 'K').length} Kubert relations and ${steps.filter(r => r[0] === 'D').length} negation pairs.`;
      return;
    }
    const r = steps[at];
    const start = at === 0 && prog === 0 ? `Two copies of w. The ringed residues now number two, so the parity obstruction is gone. ` : '';
    if (r[0] === 'K') {
      const poly = []; for (let k = 0; k < r[1]; k++) poly.push(res(r[2] + k * m / r[1]));
      const name = { 2: 'The diameter', 3: 'The triangle', 5: 'The pentagon' }[r[1]], pt = res(r[1] * r[2]);
      say.innerHTML = start + (r[3] > 0
        ? `<b>${name} <span class="m">${set(poly)}</span></b> closes onto the point <span class="m">${pt}</span>.`
        : `<b>The point <span class="m">${pt}</span></b> opens into ${name.toLowerCase()} <span class="m">${set(poly)}</span>.`);
    } else say.innerHTML = start + `<b>The pair <span class="m">${set([res(r[1]), res(-r[1])])}</span></b> is a residue and its negative, and is removed.`;
  }

  function begin() {
    if (!doubling || at >= steps.length) { clear(); doubling = true; state = doubled(m); tell(); }
  }
  function finishStep() {
    const r = steps[at], v = relationVector(m, r);
    state = state.map((x, a) => x - r[3] * v[a]);
    at++; prog = 0; rest = .3;
    if (single || at >= steps.length) { running = false; single = false; }
    tell();
  }
  cancelBtn.addEventListener('click', () => { begin(); running = true; single = false; rest = .7; stage.touch(); if (still.matches) { while (at < steps.length) finishStep(); } });
  stepBtn.addEventListener('click', () => { begin(); if (still.matches) { finishStep(); stage.touch(); return; } running = true; single = true; rest = 0; stage.touch(); });
  $('#reset').addEventListener('click', () => load(m));

  const stage = new Stage('#cv-circle', (c, w, h, dt) => {
    if (turn < 1) { turn = Math.min(1, turn + dt / 2.1); lam = lerp(from, t, easeInOut(turn)); }
    if (running) { if (rest > 0) rest -= dt; else { prog += dt / 1.25; if (prog >= 1) finishStep(); } }

    const beamH = 78, R = Math.min(w * .36, (h - beamH) * .4), cx = w / 2, cy = (h - beamH) / 2 + 4;
    const xy = (turns, rad) => [cx + Math.cos(turns * TAU) * rad, cy - Math.sin(turns * TAU) * rad];
    const at0 = a => pos(a, lam);
    const M = TORSION[m].M;

    line(c, cx - R - 26, cy, cx + R + 26, cy, rgba(INK, .22), 1);
    dot(c, cx, cy, R, rgba(DRAFT, .55), rgba(INK), 1.3);
    dot(c, cx, cy, R * .985, null, rgba(INK, .3), .7);
    for (let a = 0; a < m; a++) {
      const [x1, y1] = xy(a / m, R - 5), [x2, y2] = xy(a / m, R + 5);
      line(c, x1, y1, x2, y2, rgba(INK, .75), 1);
      if (a && a % M === 0) { const [x, y] = xy(a / m, R); dot(c, x, y, 13, null, rgba(OCHRE), 1.8); }
      const [lx, ly] = xy(a / m, R - 21);
      write(c, String(a), lx, ly, { font: FONT.mono(m > 20 ? 11.5 : 13, 500), align: 'center', color: a % M === 0 && a ? rgba([126, 85, 16]) : rgba(SLATE) });
    }

    /* what is leaving, what is arriving */
    const hold = new Array(m).fill(0), arrive = [];
    if (running && prog > 0 && at < steps.length) {
      const r = steps[at], e = easeInOut(prog);
      const scaleT = a => mod(a * t, m) / m;
      if (r[0] === 'K') {
        const poly = []; for (let k = 0; k < r[1]; k++) poly.push(mod(r[2] + k * m / r[1], m));
        const pt = mod(r[1] * r[2], m), pp = poly.map(a => xy(scaleT(a), R)), q = xy(scaleT(pt), R);
        c.beginPath(); pp.forEach((p, i) => i ? c.lineTo(p[0], p[1]) : c.moveTo(p[0], p[1])); c.closePath();
        c.fillStyle = rgba(VERD, .13 * Math.sin(Math.PI * prog)); c.fill();
        c.strokeStyle = rgba(VERD, .2 + .8 * Math.sin(Math.PI * prog)); c.lineWidth = 1.6; c.stroke();
        (r[3] > 0 ? poly : [pt]).forEach(a => hold[a]++);
        pp.forEach(p => { const k = r[3] > 0 ? e : 1 - e; arrive.push([lerp(p[0], q[0], k), lerp(p[1], q[1], k), 1]); });
      } else {
        const a = r[1], b = mod(-a, m), p = xy(scaleT(a), R), q = xy(scaleT(b), R), mid = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
        line(c, p[0], p[1], q[0], q[1], rgba(VERM, .25 + .75 * Math.sin(Math.PI * prog)), 1.8);
        hold[a]++; hold[b]++;
        [p, q].forEach(s => arrive.push([lerp(s[0], mid[0], e), lerp(s[1], mid[1], e), 1 - clamp((prog - .75) * 4, 0, 1)]));
      }
    }
    if (!doubling) {
      const pts = TORSION[m].w.map(a => xy(at0(a), R));
      c.beginPath(); pts.forEach((p, i) => i ? c.lineTo(p[0], p[1]) : c.moveTo(p[0], p[1])); c.closePath();
      c.fillStyle = rgba(VERD, .1); c.fill(); c.strokeStyle = rgba(VERD, .55); c.lineWidth = 1.2; c.stroke();
      TORSION[m].w.forEach(a => { const p = xy(at0(a), R), q = xy(-at0(a), R); c.setLineDash([2, 5]); line(c, p[0], p[1], q[0], q[1], rgba(VERM, .75), 1.1); c.setLineDash([]); dot(c, q[0], q[1], 3, rgba(VELLUM), rgba(VERM), 1.3); });
    }
    state.forEach((n, a) => {
      n -= hold[a];
      const ang = doubling ? mod(a * t, m) / m : at0(a);
      for (let j = 0; j < Math.abs(n); j++) {
        const [x, y] = xy(ang, R + (n > 0 ? j * 15 : -(j + 1) * 15 - 16));
        n > 0 ? dot(c, x, y, 7.2, rgba(VERD), rgba(VELLUM), 1.6) : dot(c, x, y, 6, rgba(VELLUM), rgba(VERM), 2);
      }
    });
    arrive.forEach(([x, y, a]) => dot(c, x, y, 7.2, rgba(VERD, a), rgba(VELLUM, a), 1.6));
    if (doubling && at >= steps.length) write(c, '2[w] = 0', cx, cy - 16, { font: FONT.disp(34, 600), align: 'center', color: rgba(VERD), halo: rgba(DRAFT, .9), haloWidth: 6 });

    /* balance beam on [0, 1], pivot at 1/2 */
    const by = h - 40, half = Math.min(w * .36, 220);
    let torque = 0; const loads = [];
    if (!doubling) TORSION[m].w.forEach(a => { const x = at0(a) - Math.floor(at0(a)) - .5; loads.push([x, 1]); torque += x; });
    else state.forEach((n, a) => { if (n) { const x = mod(a * t, m) / m; loads.push([x === 0 ? 0 : x - .5, n]); torque += x === 0 ? 0 : n * (x - .5); } });
    const tilt = clamp(torque * .22, -.22, .22), ct = Math.cos(tilt), st = Math.sin(tilt);
    const on = (u, v) => [cx + u * 2 * half * ct - v * st, by + u * 2 * half * st + v * ct];
    const e1 = on(-.5, 0), e2 = on(.5, 0);
    line(c, e1[0], e1[1], e2[0], e2[1], rgba(INK), 2);
    loads.forEach(([x, n]) => { for (let j = 0; j < Math.min(4, Math.abs(n)); j++) { const p = on(x, -7 - j * 11); n > 0 ? dot(c, p[0], p[1], 5.2, rgba(VERD)) : dot(c, p[0], p[1], 4.6, rgba(VELLUM), rgba(VERM), 1.6); } });
    c.beginPath(); c.moveTo(cx, by + 1); c.lineTo(cx - 9, by + 17); c.lineTo(cx + 9, by + 17); c.closePath(); c.fillStyle = rgba(INK); c.fill();
    write(c, '0', cx - half - 13, by + 14, { font: FONT.mono(13), align: 'center' });
    write(c, '1', cx + half + 13, by + 14, { font: FONT.mono(13), align: 'center' });
    write(c, '½', cx, by + 30, { font: FONT.mono(13), align: 'center' });
    return turn < 1 || running;
  });

  const tower = towers();
  $$('[data-m]').forEach(b => b.addEventListener('click', () => {
    press($$('[data-m]'), b); load(+b.dataset.m); tower.set(+b.dataset.m);
  }));
  $('#q76').addEventListener('click', () => { tower.set(76); });
  load(12); tower.set(12);
}

function towers() {
  const TOWER = {
    12: { w: [1, 8, 9], levels: [12, 36, 108], why: ['3²', '3³'] },
    15: { w: [1, 6, 10, 13], levels: [15, 45, 135], why: ['3²', '3³'] },
    20: { w: [1, 12, 17], levels: [20, 100, 500], why: ['5²', '5³'] },
    24: { w: [1, 8, 9], levels: [12, 24, 48, 96], why: ['2³', '2⁴', '2⁵'] },
    30: { w: [1, 6, 10, 13], levels: [15, 30, 90, 270], why: ['2', '3²', '3³'] },
    76: { w: [7, 8, 19, 23, 27, 35, 38, 47, 51, 55, 71, 75], levels: [76, 152, 304], why: ['2³', '2⁴'] }
  };
  const PARTS = [
    { n: 'S', p: [35, 47, 71, 75], col: VERD },
    { n: 'T₁', p: [7, 8, 19, 55, 63], col: INK },
    { n: 'T₂', p: [13, 23, 27, 38, 51], col: OCHRE }
  ];
  let key = 12, T = TOWER[12], fall = 0, want = 0, top = 0, spin = .4;
  const btn = $('#collapse'), say = $('#tower-out'), b76 = $('#q76');

  function tell() { phrase(); say.innerHTML = vars(say.innerHTML); }
  function phrase() {
    const n = T.levels.length - 1, D = T.levels[n], core = T.levels[0];
    $('span', btn).textContent = want ? 'Raise tower' : 'Collapse tower';
    if (!want) say.innerHTML = `<b>${T.levels.slice().reverse().join(' → ')}.</b> The top circle has ${D} residues. The threads are ${T.w.length} residues representing the generator of ${core}, which keep their angle at every level.`;
    else if (key === 76) say.innerHTML = `<b>${D} reduces to 76, and the 12 residues split.</b> One surface S and two threefolds T₁, T₂, joined along the broken pair (63, 13). The class passes from a 10-fold to the 4-fold S × (C₁ × C₂), where it remains open.`;
    else say.innerHTML = `<b>B<sub>${D}</sub> = (K<sub>${D}</sub> + D<sub>${D}</sub>) + lift(B<sub>${core}</sub>).</b> The ${D - core} residues added by the tower contribute only relations and negation pairs. Every class is lifted from the core, ${core}.`;
  }
  btn.addEventListener('click', () => { want = want ? 0 : 1; if (still.matches) { fall = want; top = want && key === 76 ? 1 : 0; } tell(); stage.touch(); });

  const stage = new Stage('#cv-tower', (c, w, h, dt) => {
    if (!clock.paused && top < .02) spin += dt * .09;
    const n = T.levels.length - 1;
    if (fall !== want) fall = want ? Math.min(1, fall + dt / (1.05 * n)) : Math.max(0, fall - dt / (.6 * n));
    const topWant = key === 76 && want && fall === 1 ? 1 : 0;
    if (top !== topWant) top = topWant ? Math.min(1, top + dt / 1.7) : Math.max(0, top - dt / .6);
    const e = easeInOut(top), angle = lerp(spin, 0, e);
    const Rx = lerp(Math.min(w * .29, 200), Math.min(w * .34, h * .36), e), Ry = lerp(Rx * .27, Rx, e);
    const cx = lerp(w * .57, w * .5, e), base = lerp(h - Ry - 26, h * .47, e);
    const G = Math.min(196, (h - 2 * Ry - 70) / n);
    const gap = j => 1 - easeOut(fall * n - (n - j)) ;     /* gap below level j */
    const lift = [0]; for (let j = 1; j <= n; j++) lift[j] = lift[j - 1] + G * gap(j);
    const P = (turns, y) => [cx + Math.cos(turns * TAU + angle) * Rx, base - y - Math.sin(turns * TAU + angle) * Ry];
    const core = T.levels[0];

    if (top < .9) T.w.forEach(a => { const p = P(a / core, 0), q = P(a / core, lift[n]); line(c, p[0], p[1], q[0], q[1], rgba(VERD, .5 * (1 - e)), 1.2); });
    for (let j = 0; j <= n; j++) {
      const D = T.levels[j], a = j ? gap(j) : 1, y = lift[j];
      if (a < .01) continue;
      c.beginPath(); c.ellipse(cx, base - y, Rx, Ry, 0, 0, TAU);
      c.fillStyle = rgba(j ? DRAFT : mix(DRAFT, VERD, .08), .5 * a); c.fill();
      c.strokeStyle = rgba(INK, lerp(.15, 1, a)); c.lineWidth = j ? 1 : 1.6; c.stroke();
      const step = j ? D / T.levels[j - 1] : 0;
      for (let r = 0; r < D; r++) {
        if (j && r % step === 0) continue;
        const p = P(r / D, y), back = Math.sin(r / D * TAU + angle) > 0;
        dot(c, p[0], p[1], j ? (D > 200 ? 1.3 : 2) : 2.2, rgba(j ? VERM : INK, (back && top < .5 ? .38 : .85) * a));
      }
      T.w.forEach(r => { const p = P(r / core, y); dot(c, p[0], p[1], j ? 4 * a : 5.2, rgba(VERD, a), rgba(VELLUM, a), 1.3); });
      if (top < .5) {
        const la = a * (1 - 2 * top);
        write(c, String(D), cx - Rx - 14, base - y - 8, { font: FONT.mono(16, 500), align: 'right', color: rgba(INK, la) });
        write(c, j ? T.why[j - 1] === '2' ? 'one factor 2' : 'power ' + T.why[j - 1] : 'core', cx - Rx - 14, base - y + 11, { font: FONT.text(14), align: 'right', color: rgba(SLATE, la) });
      }
    }
    if (e > .02) {
      for (const part of PARTS) {
        const pts = part.p.map(r => P(r / 76, 0));
        c.beginPath(); pts.forEach((p, i) => i ? c.lineTo(p[0], p[1]) : c.moveTo(p[0], p[1])); c.closePath();
        c.fillStyle = rgba(part.col, .1 * e); c.fill(); c.strokeStyle = rgba(part.col, e); c.lineWidth = 1.7; c.stroke();
        part.p.forEach(r => {
          const p = P(r / 76, 0), broken = r === 63 || r === 13;
          dot(c, p[0], p[1], broken ? 6 : 5.4, broken ? rgba(VELLUM, e) : rgba(part.col, e), rgba(broken ? VERM : VELLUM, e), broken ? 2 : 1.3);
          const o = 1.11, q = [cx + (p[0] - cx) * o, base + (p[1] - base) * o];
          write(c, String(r), q[0], q[1], { font: FONT.mono(12.5, 500), align: 'center', color: rgba(broken ? VERM : INK, e) });
        });
      }
      const a = P(63 / 76, 0), b = P(13 / 76, 0); c.setLineDash([5, 5]); line(c, a[0], a[1], b[0], b[1], rgba(VERM, e), 1.8); c.setLineDash([]);
      let x = w / 2 - 128;
      [['S, surface', VERD], ['T₁', INK], ['T₂', OCHRE], ['broken pair', VERM]].forEach(([s, col]) => {
        line(c, x, h - 15, x + 16, h - 15, rgba(col, e), 2.4);
        write(c, s, x + 22, h - 14, { font: FONT.text(14.5), color: rgba(INK, e) }); x += 34 + c.measureText(s).width;
      });
    }
    return fall !== want || top !== topWant || (!clock.paused && top < .02);
  });

  return { set(k) { key = k; T = TOWER[k]; want = 0; fall = 0; top = 0; b76.setAttribute('aria-pressed', String(k === 76)); tell(); stage.touch(); if (k === 76) { want = 1; if (still.matches) { fall = 1; top = 1; } tell(); } } };
}

/* ------------------------------------------------------------------ */
/* Plate IV. Reciprocity and the sign of the stabilizer                 */
/* ------------------------------------------------------------------ */

function reciprocity() {
  const PR = [3, 7, 11, 19, 23, 31, 43, 47];
  const TINT = [GOLD, [185, 226, 210], [244, 178, 162], [178, 205, 240], [246, 241, 231]];
  const a = $('#pa'), b = $('#pb'), out = $('#recip-out');
  [a, b].forEach(s => { s.innerHTML = PR.map(p => `<option>${p}</option>`).join(''); });
  let cls, orders, oi = 0, u, cyc, where, beat = 0, hover = null, rowOf, colOf, maxLen;

  /* 0, then squares in cyclic order, then the rest: multiplication becomes a shift. */
  function axis(p) {
    let g = 2; while (orderOf(g, p) !== p - 1) g++;
    const sq = [], ns = []; let x = 1;
    for (let i = 0; i < p - 1; i++) { (i % 2 ? ns : sq).push(x); x = x * g % p; }
    return { zero: [0], sq, ns };
  }
  function choose(p1, p2) {
    if (p1 === p2) p2 = PR.find(p => p !== p1);
    a.value = p1; b.value = p2;
    cls = rpClass(p1, p2);
    const by = {}; cls.stab.forEach(s => { const o = orderOf(s, cls.q); if (o > 1 && !by[o]) by[o] = s; });
    orders = Object.keys(by).map(Number).sort((x, y) => y - x).map(o => by[o]);
    const R = axis(cls.r), P = axis(cls.p);
    rowOf = new Map([...R.sq, ...R.ns, 0].map((v, i) => [v, i]));
    colOf = new Map([0, ...P.sq, ...P.ns].map((v, i) => [v, i]));
    oi = 0; use();
  }
  function use() {
    u = orders[oi % orders.length]; cyc = cyclesOf(cls, u); where = new Map(); beat = 0; maxLen = cyc[0].length;
    cyc.forEach((c, i) => c.forEach((x, j) => where.set(x, [i, j])));
    const { r, p, q } = cls, n = cls.support.length, counts = {};
    cyc.forEach(c => { counts[c.length] = (counts[c.length] || 0) + 1; });
    const parts = Object.keys(counts).map(Number).sort((x, y) => y - x).map(l => counts[l] > 1 ? `${counts[l]} × ${l}` : `${l}`).join(' + ');
    const status = q < 65 ? 'below 65, already closed' : q <= 330 ? 'an open generator' : 'a generator beyond the atlas';
    out.innerHTML = vars(`<p><b>r = ${r}, p = ${p}.</b> ${r} is a square mod ${p}, and ${p} is not a square mod ${r}. The degree is q = ${q}, ${status}.</p>
      <p><b>Length (r−1)/2 · (p+1)/2 = <span class="m">${(r - 1) / 2} · ${(p + 1) / 2} = ${n}</span>.</b> The exact number of residues in this class. ${r === 3 ? `For r = 3 it is also the certified minimum at degree q.` : `The theorem fixes the length of this class. It does not say no shorter class exists.`}</p>
      <p><b>Multiply by ${u}: <span class="m">${parts}</span>.</b> ${cyc.length === 1 ? 'One cycle' : cyc.length + ' cycles'}, all of odd length, so the sign is +1. The stabilizer has order ${cls.stab.length}, which is odd.</p>`);
    [tour, grid, wheels].forEach(s => s.touch());
  }
  a.addEventListener('change', () => choose(+a.value, +b.value));
  b.addEventListener('change', () => { if (a.value === b.value) a.value = PR.find(p => p !== +b.value); choose(+a.value, +b.value); });
  $('#next-u').addEventListener('click', () => { oi++; use(); });

  /* ---- tournament ---- */
  const edges = [];
  PR.forEach((x, i) => PR.slice(i + 1).forEach(y => { edges.push(legendre(x, y) === 1 ? [x, y] : [y, x]); }));
  let ring = {};
  const tour = new Stage('#cv-tourney', (c, w, h) => {
    const R = Math.min(w, h) * .39, cx = w / 2, cy = h / 2;
    PR.forEach((p, i) => { const t = -Math.PI / 2 + i / PR.length * TAU; ring[p] = [cx + R * Math.cos(t), cy + R * Math.sin(t)]; });
    const arrow = (e, col, lw, headed) => {
      const [p, q] = [ring[e[0]], ring[e[1]]], L = Math.hypot(q[0] - p[0], q[1] - p[1]), ux = (q[0] - p[0]) / L, uy = (q[1] - p[1]) / L;
      const s = [p[0] + ux * 19, p[1] + uy * 19], t = [q[0] - ux * 21, q[1] - uy * 21];
      line(c, s[0], s[1], t[0], t[1], col, lw);
      const k = headed ? 9 : 5.5, m = headed ? t : [lerp(s[0], t[0], .8), lerp(s[1], t[1], .8)];
      c.beginPath(); c.moveTo(m[0] + ux * 2, m[1] + uy * 2); c.lineTo(m[0] - ux * k - uy * k * .5, m[1] - uy * k + ux * k * .5); c.lineTo(m[0] - ux * k + uy * k * .5, m[1] - uy * k - ux * k * .5); c.closePath(); c.fillStyle = col; c.fill();
    };
    edges.forEach(e => arrow(e, rgba(VELLUM, e === hover ? .9 : .3), e === hover ? 1.8 : 1));
    arrow([cls.r, cls.p], rgba(GOLD), 2.8, true);
    PR.forEach(p => {
      const on = p === cls.r || p === cls.p;
      dot(c, ring[p][0], ring[p][1], 17, rgba(on ? GOLD : FIELD), rgba(on ? GOLD : VELLUM, on ? 1 : .8), 1.4);
      write(c, String(p), ring[p][0], ring[p][1] + .5, { font: FONT.mono(14.5, 500), align: 'center', color: rgba(on ? INK : VELLUM) });
    });
  });
  const near = e => {
    const [x, y] = tour.at(e); let best = null, bd = 13;
    for (const ed of edges) {
      const [p, q] = [ring[ed[0]], ring[ed[1]]], dx = q[0] - p[0], dy = q[1] - p[1];
      const t = clamp(((x - p[0]) * dx + (y - p[1]) * dy) / (dx * dx + dy * dy), .12, .88), d = Math.hypot(x - p[0] - t * dx, y - p[1] - t * dy);
      if (d < bd) { bd = d; best = ed; }
    }
    return best;
  };
  tour.cv.addEventListener('pointermove', e => { const n = near(e); if (n !== hover) { hover = n; tour.touch(); } });
  tour.cv.addEventListener('pointerleave', () => { hover = null; tour.touch(); });
  tour.cv.addEventListener('click', e => { const n = near(e); if (n) choose(n[0], n[1]); });

  /* ---- shared beat: hold, then one application of u ---- */
  const turnOf = () => { const f = beat % 1; return Math.floor(beat) + easeInOut((f - .38) / .62); };
  const colour = i => TINT[i % TINT.length];

  const grid = new Stage('#cv-grid', (c, w, h, dt) => {
    if (!clock.paused) beat += dt / 2.1;
    const { r, p } = cls, flip = p < r && w > h, nx = flip ? r : p, ny = flip ? p : r;
    const t = Math.min((w - 60) / nx, (h - 44) / ny), W = nx * t, H = ny * t, x0 = Math.max(30, (w - W) / 2), y0 = (h - 40 - H) / 2 + 20;
    const cell = (row, col) => flip ? [x0 + (row + .5) * t, y0 + (col + .5) * t] : [x0 + (col + .5) * t, y0 + (row + .5) * t];
    c.fillStyle = rgba(VELLUM, .06); c.fillRect(x0, y0, W, H);
    for (let i = 0; i < r; i++) for (let j = 0; j < p; j++) { const [x, y] = cell(i, j); dot(c, x, y, clamp(t * .07, .8, 1.8), rgba(VELLUM, .4)); }
    const hr = (r - 1) / 2, hp = (p + 1) / 2, bw = (flip ? hr : hp) * t, bh = (flip ? hp : hr) * t;
    c.fillStyle = rgba(VELLUM, .1); c.fillRect(x0, y0, bw, bh); c.strokeStyle = rgba(GOLD); c.lineWidth = 1.6; c.strokeRect(x0, y0, bw, bh);
    const k = turnOf(), n = Math.floor(k), f = k - n;
    for (const x of cls.support) {
      const [i, j] = where.get(x), cy = cyc[i], from = cy[(j + n) % cy.length], to = cy[(j + n + 1) % cy.length];
      const A = cell(rowOf.get(from % r), colOf.get(from % p)), B = cell(rowOf.get(to % r), colOf.get(to % p));
      const hop = Math.sin(Math.PI * f) * t * .25;
      dot(c, lerp(A[0], B[0], f), lerp(A[1], B[1], f) - hop, clamp(t * .33, 1.8, 10), rgba(colour(i)), x === cyc[0][0] ? rgba([255, 255, 255]) : null, 2);
    }
    write(c, `${flip ? hr : hp}`, x0 + bw / 2, y0 - 11, { font: FONT.mono(14.5, 500), align: 'center', color: rgba(GOLD) });
    write(c, `${flip ? hp : hr}`, x0 - 10, y0 + bh / 2, { font: FONT.mono(14.5, 500), align: 'right', color: rgba(GOLD) });
    write(c, flip ? `residues mod ${r} across, mod ${p} down` : `residues mod ${p} across, mod ${r} down`, x0 + W / 2, Math.min(h - 9, y0 + H + 15), { font: FONT.text(15), align: 'center', color: rgba(VELLUM) });
    return !clock.paused;
  });

  const wheels = new Stage('#cv-cycles', (c, w, h) => {
    let k = 130, rows;
    const rad = l => 7 + k * Math.pow(l / maxLen, .62);
    for (; k > 1; k *= .94) {
      rows = [[]]; let x = 0, y = 0, rh = 0, ok = true;
      for (const cy of cyc) {
        const d = 2 * rad(cy.length) + 14;
        if (x + d > w && x) { rows.push([]); y += rh; x = 0; rh = 0; }
        rows[rows.length - 1].push(cy); x += d; rh = Math.max(rh, d);
        if (d > w) ok = false;
      }
      if (ok && y + rh <= h - 6) break;
    }
    const height = rows.reduce((s, r) => s + Math.max(...r.map(cy => 2 * rad(cy.length) + 14)), 0);
    let y = (h - height) / 2, i = 0; const turn = turnOf();
    for (const row of rows) {
      const wd = row.reduce((s, cy) => s + 2 * rad(cy.length) + 14, 0), rh = Math.max(...row.map(cy => 2 * rad(cy.length) + 14));
      let x = (w - wd) / 2;
      for (const cy of row) {
        const R = rad(cy.length), cx = x + R + 7, yy = y + rh / 2, L = cy.length, col = colour(i);
        if (L > 1) dot(c, cx, yy, R, null, rgba(col, .5), 1);
        for (let j = 0; j < L; j++) {
          const a = -Math.PI / 2 + (j + (L > 1 ? turn : 0)) / L * TAU, rr = L > 1 ? R : 0;
          dot(c, cx + rr * Math.cos(a), yy + rr * Math.sin(a), clamp(R * 2.4 / Math.max(L, 5), 1.1, 5.5), rgba(col), i === 0 && j === 0 ? rgba([255, 255, 255]) : null, 2);
        }
        if (R > 15) write(c, String(L), cx, yy + 1, { font: FONT.disp(clamp(R * .72, 16, 44), 600), align: 'center', color: rgba(VELLUM) });
        else if (L === 1) write(c, '1', cx + 13, yy, { font: FONT.mono(13), align: 'left', color: rgba(VELLUM) });
        x += 2 * R + 14; i++;
      }
      y += rh;
    }
    return !clock.paused;
  });

  choose(11, 7);
}

/* ------------------------------------------------------------------ */
/* Plate V. Hodge diamonds of the candidates                            */
/* ------------------------------------------------------------------ */

function diamonds() {
  const tabs = $('#tabs'), out = $('#diamond-out');
  Object.entries(VARIETIES).forEach(([k, v]) => {
    v.row = hodgeRow(v.d, v.f, v.dim, v.prim);
    const b = document.createElement('button');
    b.type = 'button'; b.dataset.v = k; b.textContent = v.tab; b.setAttribute('aria-pressed', 'false');
    b.addEventListener('click', () => pick(k)); tabs.append(b);
  });
  let key = null, V, t = 1, pulse = 0;
  function pick(k) {
    if (k === key) return;
    key = k; V = VARIETIES[k]; t = still.matches ? 1 : 0;
    press($$('button', tabs), $(`[data-v="${k}"]`, tabs));
    out.innerHTML = vars(`<p>${V.say}</p><p>${V.prim ? 'Primitive middle row' : 'Middle row'}: <b>(${V.row.slice().reverse().join(', ')})</b></p>`);
    stage.touch();
  }
  const stage = new Stage('#cv-diamond', (c, w, h, dt) => {
    if (t < 1) t = Math.min(1, t + dt / 1.1);
    if (!clock.paused) pulse += dt;
    const n = V.dim, e = easeOut(t), U = Math.min((w - 20) / (2 * n + 2), (h - 56) / (2 * n + 2) * 1.0), cx = w / 2, cy = h / 2 - 4;
    const rh = (x, y, r) => { c.beginPath(); c.moveTo(x, y - r); c.lineTo(x + r, y); c.lineTo(x, y + r); c.lineTo(x - r, y); c.closePath(); };
    const XY = (p, q) => [cx + (p - q) * U, cy + (n - p - q) * U];
    for (let p = 0; p <= n; p++) for (let q = 0; q <= n; q++) if (p + q !== n) { const [x, y] = XY(p, q); rh(x, y, U * .9); c.strokeStyle = rgba(VELLUM, .13); c.lineWidth = 1; c.stroke(); }

    for (let q = 0; q <= n; q++) {
      const p = n - q, v = V.row[q], [x, y] = XY(p, q), mid = p === q, r = U * .9;
      const col = !v ? VELLUM : mid ? VERDSOFT : Math.min(p, q) === n / 2 - 1 && n > 4 ? [226, 178, 150] : VERMSOFT;
      const wing = v && !mid, amp = wing ? .82 + .18 * Math.sin(pulse * 2.2) : 1;
      if (v) {
        const reach = r * (wing ? 2.5 : 2.1) * e, g = c.createRadialGradient(x, y, 0, x, y, Math.max(1, reach));
        g.addColorStop(0, rgba(wing ? VERM : VERD, .75 * amp * e)); g.addColorStop(.45, rgba(wing ? VERM : VERD, .3 * amp * e)); g.addColorStop(1, rgba(wing ? VERM : VERD, 0));
        c.fillStyle = g; c.fillRect(x - reach, y - reach, 2 * reach, 2 * reach);
        rh(x, y, r); c.fillStyle = rgba(wing ? VERM : VERD, (wing ? .92 : .95) * e); c.fill();
        c.save(); rh(x, y, r); c.clip(); c.beginPath();
        for (let k = -r; k < r; k += 5) { c.moveTo(x - r, y + k); c.lineTo(x + r, y + k + r * .0); }
        c.strokeStyle = rgba(VELLUM, .09 * e); c.lineWidth = 1; c.stroke(); c.restore();
      } else { rh(x, y, r); c.fillStyle = rgba(NIGHT, 1); c.fill(); }
      rh(x, y, r); c.strokeStyle = rgba(col, v ? 1 : .55); c.lineWidth = v ? 1.8 : 1.1; c.stroke();
      write(c, String(Math.round(v * e)), x, y + 1, { font: FONT.disp(clamp(U * (v > 99 ? .72 : .86), 17, 52), 600), align: 'center', color: v ? rgba([255, 255, 255]) : rgba(VELLUM, .75) });
      write(c, `(${p}, ${q})`, x, y + r + 13, { font: FONT.mono(clamp(U * .27, 11.5, 15)), align: 'center', color: rgba(VELLUM), halo: rgba(NIGHT, .85), haloWidth: 5 });
    }
    write(c, V.name, 0, 16, { font: FONT.disp(w < 480 ? 20 : 26, 600), color: rgba(VELLUM) });
    if (V.wing !== null) {
      const [x, y] = XY(n - V.wing, V.wing), yy = y - U * .9 - 22, s = V.cap || 'transcendental';
      line(c, x, y - U * .9 - 4, x, yy + 8, rgba(VERMSOFT), 1.3);
      write(c, s, clamp(x, 0, w - c.measureText(s).width), yy - 2, { font: FONT.text(w < 480 ? 14.5 : 16.5), align: 'center', color: rgba(VERMSOFT), halo: rgba(NIGHT, .9), haloWidth: 6 });
    }
    return t < 1 || (!clock.paused && V.wing !== null);
  });
  pick('q69');
  return { hodge: pick };
}

/* ------------------------------------------------------------------ */
/* Page behaviour                                                       */
/* ------------------------------------------------------------------ */

function typeset() {
  if (!window.renderMathInElement) return;                 /* HTML fallbacks stay in place */
  $$('.tx').forEach(el => {
    const keep = el.innerHTML, shown = el.classList.contains('tx-d');
    el.textContent = shown ? `\\[${el.dataset.tex}\\]` : `\\(${el.dataset.tex}\\)`;
    try {
      window.renderMathInElement(el, { delimiters: [{ left: '\\[', right: '\\]', display: true }, { left: '\\(', right: '\\)', display: false }], throwOnError: true });
      if (!el.querySelector('.katex')) el.innerHTML = keep;
    } catch (err) { el.innerHTML = keep; }
  });
}

function boot() {
  typeset();
  fibration();
  const acts = { ...landscape() };
  torsion();
  reciprocity();
  Object.assign(acts, diamonds());

  const run = script => script.split(';').forEach(s => { const [k, v] = s.split(':'); acts[k](v); });
  const wide = matchMedia('(min-width: 1081px)');

  /* Reading position drives the sticky plates; manual choices persist until the next passage. */
  const io = new IntersectionObserver(es => {
    es.forEach(e => { if (e.isIntersecting && wide.matches) run(e.target.dataset.act); });
  }, { rootMargin: '-42% 0px -52% 0px' });
  $$('.step').forEach(s => io.observe(s));

  $$('[data-go]').forEach(b => b.addEventListener('click', () => {
    run(b.dataset.go);
    if (!wide.matches) b.closest('.scrolly').querySelector('figure').scrollIntoView({ block: 'start', behavior: still.matches ? 'auto' : 'smooth' });
  }));

  const toggle = $('#motion');
  const label = () => {
    toggle.setAttribute('aria-pressed', String(clock.paused));
    $('span', toggle).textContent = clock.paused ? 'Play motion' : 'Pause motion';
    $('use', toggle).setAttribute('href', clock.paused ? '#i-play' : '#i-pause');
  };
  toggle.addEventListener('click', () => { clock.paused = !clock.paused; label(); stages.forEach(s => s.touch()); });
  still.addEventListener('change', () => { clock.paused = still.matches; label(); stages.forEach(s => s.touch()); });
  label();

  $$('[data-copy]').forEach(b => {
    const name = b.textContent;
    b.addEventListener('click', async () => {
      const src = document.getElementById(b.dataset.copy);
      try { await navigator.clipboard.writeText(src.textContent); b.textContent = 'Copied'; }
      catch (err) { getSelection().selectAllChildren(src); b.textContent = 'Selected. Press Ctrl+C'; }
      setTimeout(() => { b.textContent = name; }, 2200);
    });
  });

  if (document.fonts && document.fonts.load) {
    Promise.all([FONT.mono(14), FONT.text(15), FONT.ital(15), FONT.disp(20), FONT.disp(20, 700)].map(f => document.fonts.load(f)))
      .then(() => stages.forEach(s => s.touch()), () => {});
  }
}

if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot); else boot();
})();
