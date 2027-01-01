{
// ===== ここを かえると あそびかたが かわる =====
const GAP = 16;             // ドミノと ドミノの 間
const DH = 34, DW = 22, DT = 6;   // ドミノの 高さ、はば、あつみ
const FAST = 7;             // ドミノが たおれる 速さ（たくさん たおすほど 速くなる）
const MAXSPEED = 12.5;        // その 一番 速いとき
const SKIP = 3;             // スペース長押しの 早送りは 何倍か
const CANNON = 400;         // 大砲の 玉が とぶ 長さ
const BOOM = 150;           // 花火と 水タンクが とどく 広さ
const MAXD = 1600;          // ドミノは 全部で 何個まで

const $ = id => document.getElementById(id), stage = $('stage'), cv = $('cv'), main = cv.getContext('2d'), calm = matchMedia('(prefers-reduced-motion:reduce)').matches;
let g = main;
const { sin, cos, PI, abs, min, max, floor, round, hypot, atan2, sign } = Math, rnd = Math.random, clamp = (v, a, b) => max(a, min(b, v)), rr = (a, b) => a + rnd() * (b - a), pick = a => a[floor(rnd() * a.length)];
const HALF = PI / 2, AX = [[1, 0], [0, 1], [-1, 0], [0, -1]];

// ================= 記録（この ブラウザの 中だけ） =================
const KEY = 'iori-domino-daitoshi'; let save = { st: [], best: [], free: null, max: 0 };
try { const s = JSON.parse(localStorage.getItem(KEY)); if (s && Array.isArray(s.st)) save = { ...save, ...s }; } catch (e) {}
const keep = () => { try { localStorage.setItem(KEY, JSON.stringify(save)); } catch (e) {} };

// ================= 音 =================
let ac, out, noise, mute = false, lastT = 0;
function audioOn() {
  try {
    if (ac) { if (ac.state !== 'running') ac.resume(); return; }
    ac = new (window.AudioContext || window.webkitAudioContext)(); try { if (navigator.audioSession) navigator.audioSession.type = 'playback'; } catch (e) {}   // 消音モードでも 鳴るように
    out = ac.createGain(); out.gain.value = .6; const cp = ac.createDynamicsCompressor(); out.connect(cp); cp.connect(ac.destination);
    noise = ac.createBuffer(1, ac.sampleRate, ac.sampleRate); const d = noise.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = rnd() * 2 - 1;
  } catch (e) { ac = null; }
}
const quietS = () => !ac || mute || scene === 'title';
function tone(type, f0, f1, len, vol, wait = 0) { if (quietS()) return; const t = ac.currentTime + wait, o = ac.createOscillator(), v = ac.createGain(); o.type = type; o.frequency.setValueAtTime(f0, t); o.frequency.exponentialRampToValueAtTime(f1, t + len); v.gain.setValueAtTime(vol, t); v.gain.exponentialRampToValueAtTime(.001, t + len); o.connect(v); v.connect(out); o.start(t); o.stop(t + len); }
function hiss(type, f0, f1, len, vol, wait = 0) { if (quietS()) return; const t = ac.currentTime + wait, s = ac.createBufferSource(), f = ac.createBiquadFilter(), v = ac.createGain(); s.buffer = noise; s.loop = true; f.type = type; f.frequency.setValueAtTime(f0, t); f.frequency.exponentialRampToValueAtTime(f1, t + len); v.gain.setValueAtTime(vol, t); v.gain.exponentialRampToValueAtTime(.001, t + len); s.connect(f); f.connect(v); v.connect(out); s.start(t, rnd() * .5); s.stop(t + len); }
const PENTA = [0, 2, 4, 7, 9]; let note = 0;
const SND = {
  tick() { if (quietS() || ac.currentTime - lastT < .03) return; lastT = ac.currentTime; const n = note++ % 28, i = n < 15 ? n : 28 - n, f = 392 * 2 ** ((PENTA[i % 5] + 12 * floor(i / 5)) / 12); tone('triangle', f, f, .16, .22); hiss('highpass', 3800, 2600, .03, .28); },   // カタカタが 音楽になる
  put() { if (quietS() || ac.currentTime - lastT < .02) return; lastT = ac.currentTime; tone('sine', rr(900, 1100), 700, .05, .16); },
  don(v) { tone('sine', 130, 30, .3 + v * .5, .5 + v * .6); hiss('lowpass', 800, 60, .25 + v * .5, .5 + v * .6); }, set() { tone('sine', 300, 150, .12, .4); }, no() { tone('triangle', 260, 170, .18, .3); },
  boom() { tone('square', 260, 35, .5, .3); hiss('lowpass', 1600, 60, .7, 1.1); }, hyu() { tone('sine', 500, 1900, .35, .18); }, ga() { tone('sawtooth', 420, 210, .2, .25); tone('square', 430, 220, .2, .12); }, pa() { tone('square', 370, 370, .5, .12); tone('square', 466, 466, .5, .12); },
  zaba() { hiss('bandpass', 400, 1700, .8, 1.1); }, goro() { hiss('lowpass', 180, 120, 1, .9); }, tun() { tone('sine', 700, 1200, .1, .4); },
  fan() { [523, 659, 784, 1047, 1319, 1568].forEach((f, i) => { tone('triangle', f, f, .45, .35, i * .09); tone('square', f / 2, f / 2, .2, .07, i * .09); }); }, hey() { [523, 659, 784].forEach((f, i) => tone('triangle', f, f, .3, .3, i * .1)); },
};

// ================= いまの ようす =================
let scene = 'title', mode = 'auto', st = 0, M = null, W = 1, H = 1, DPR = 1;
let D = [], I = [];                 // ドミノと、建物・しかけ
let movers = [], bits = [], tasks = [], undo = [];
let run = 0;                        // 0 並べている / 1 たおれている / 2 終わった
let time = 0, calmT = 0, count = 0, shake = 0, tool = 'domino', turn = 0, hint = false, fast = false, loop = 0, fed = 0, touched = false, paused = false, pokeAt = null;
const cam = { x: 0, y: 0, z: 1 }, fit = { x: 0, y: 0, z: 1 }, mouse = { x: 0, y: 0, on: false, sh: false }, keys = {};
const MO = k => MODEL[k], isBig = e => e.k === 'big';
const later = (s, f) => tasks.push({ t: time + s, f });

// ---- 座標：町の (x,y,z) → ななめ上から見た 絵の 場所 ----
const P = (x, y, z) => [(x - y) * .8, (x + y) * .45 - z * .85];
const ground = (sx, sy, up = 0) => { const X = (sx - W / 2) / cam.z + cam.x, Y = (sy - H / 2) / cam.z + cam.y + up, a = X / .8, b = Y / .45; return { x: (a + b) / 2, y: (b - a) / 2 }; };
const screen = (x, y, z = 0) => { const p = P(x, y, z); return { x: W / 2 + (p[0] - cam.x) * cam.z, y: H / 2 + (p[1] - cam.y) * cam.z }; };

// ---- 近くの ドミノを すぐ 見つけるための マス目 ----
const CELL = 50; let grid = new Map();
const gk = (x, y) => floor(x / CELL) * 1000 + floor(y / CELL);
function regrid() { grid = new Map(); for (const d of D) inGrid(d); }
function inGrid(d) { const k = gk(d.x, d.y), a = grid.get(k); if (a) a.push(d); else grid.set(k, [d]); }
function near(x, y, r, f) { const x0 = floor((x - r) / CELL), x1 = floor((x + r) / CELL), y0 = floor((y - r) / CELL), y1 = floor((y + r) / CELL); for (let i = x0; i <= x1; i++) for (let j = y0; j <= y1; j++) { const a = grid.get(i * 1000 + j); if (a) for (let n = a.length; n--;) f(a[n]); } }

// ================= 町を 作る =================
const item = (k, x, y, d = 0) => ({ k, x, y, d, st: 0, a: 0, va: 0, Fx: 1, Fy: 0, z: 0, c: 0 });
const inWater = (x, y, m = 0) => M.mizu.some(w => x > w[0] - m && x < w[0] + w[2] + m && y > w[1] - m && y < w[1] + w[3] + m);
const inBoard = (x, y, m) => x > m && y > m && x < M.size - m && y < M.size - m;
// 物の 足元（電車は 3両分）
const pts = e => e.k === 'densha' ? [0, 46, 92].map(l => ({ x: e.x - AX[e.d][0] * l, y: e.y - AX[e.d][1] * l })) : [e];
const rx = e => isBig(e) && !(e.d % 2) ? 9 : MO(e.k).r, ry = e => isBig(e) && e.d % 2 ? 9 : MO(e.k).r;      // 巨大ドミノだけ うすい
const over = (e, x, y, m) => pts(e).some(p => abs(x - p.x) < rx(e) + m && abs(y - p.y) < ry(e) + m);
function deco() {      // 木と 車を ぱらぱら 置く（ドミノを 並べると どく）
  const n = M.size / 22, line = (x, y) => M.ans.some(s => s.some((p, i) => { const q = s[i + 1]; if (!q) return false; const t = clamp(((x - p[0]) * (q[0] - p[0]) + (y - p[1]) * (q[1] - p[1])) / ((q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2), 0, 1); return hypot(x - p[0] - t * (q[0] - p[0]), y - p[1] - t * (q[1] - p[1])) < 30; }));
  for (let i = 0; i < n * 3 && I.length < n + M.mono.length; i++) {
    const road = i % 3 === 0 && M.rx.length + M.ry.length; let x = rr(20, M.size - 20), y = rr(20, M.size - 20), d = 0, k = 'ki';
    if (road) { k = 'kuruma'; if (rnd() < M.ry.length / (M.rx.length + M.ry.length)) y = pick(M.ry) + pick([-13, 13]); else { x = pick(M.rx) + pick([-13, 13]); d = 1; } }
    else if (M.rx.some(r => abs(r - x) < 40) || M.ry.some(r => abs(r - y) < 40)) continue;
    if (inWater(x, y, 24) || line(x, y) || I.some(e => pts(e).some(p => hypot(p.x - x, p.y - y) < MO(e.k).r + 30)) || (M.night !== undefined && M.mono.some(m => m[0] === 'densha' && abs((m[3] ? x : y) - (m[3] ? m[1] : m[2])) < 30))) continue;
    const e = item(k, x, y, d); e.c = floor(rnd() * 5); I.push(e);
  }
}
function load(m, s) {
  mode = m; st = s; D = []; I = []; grid = new Map(); undo = []; movers = []; bits = []; tasks = []; run = 0; count = 0; hint = false; touched = false; pokeAt = null; note = 0;
  if (m === 'st') { M = MACHI[s]; I = M.mono.map(a => item(...a)); deco(); tool = 'domino'; }
  else {
    M = { n: m === 'free' ? '自由な町' : 'おまかせ大都市', size: m === 'free' ? 900 : 1080, mizu: [], rx: m === 'free' ? [310, 610] : [], ry: m === 'free' ? [310, 610] : [], mono: [], ans: [], night: m === 'auto' && rnd() < .4 ? 1 : 0 };
    if (m === 'free') { tool = 'domino'; const f = save.free; if (f) { try { restore(f); } catch (e) { D = []; I = []; } } else deco(); }
    else { tool = 'yubi'; omakase(); }
  }
  regrid(); size(); Object.assign(cam, fit); cam.z *= calm ? 1 : .85; buttons();
}
const pack = () => ({ D: D.map(d => [round(d.x * 10) / 10, round(d.y * 10) / 10, round(d.th * 100) / 100, d.c]), I: I.map(e => [e.k, round(e.x), round(e.y), e.d, e.c]) });
function restore(f) { D = f.D.map(d => dom(+d[0], +d[1], +d[2], +d[3])); I = f.I.filter(a => MODEL[a[0]]).map(a => { const e = item(a[0], +a[1], +a[2], a[3] & 3); e.c = a[4] | 0; return e; }); regrid(); }
const mark = () => { undo.push(pack()); if (undo.length > 40) undo.shift(); };
const keepFree = () => { if (mode === 'free') { save.free = pack(); keep(); } };
function standUp() {     // 全部 立て直す
  for (const e of [...D, ...I]) { e.st = 0; e.a = 0; e.va = 0; e.z = 0; e.off = 0; if (e.x0 !== undefined) { e.x = e.x0; e.y = e.y0; e.x0 = undefined; } }
  movers = []; tasks = []; bits = []; run = 0; count = 0; note = 0; $('end').hidden = true; buttons();
}

// ---- ドミノを 並べる ----
const dom = (x, y, th, c) => ({ x, y, th, c, st: 0, a: 0, va: 0, Fx: 1, Fy: 0 });
let pen = null, hue = 0;
function canPut(x, y) {
  if (D.length >= MAXD || !inBoard(x, y, 8) || inWater(x, y, 4)) return false;
  for (const e of I) if (!MO(e.k).deco && over(e, x, y, 5)) return false;
  let ok = true; near(x, y, 11, d => { if (hypot(d.x - x, d.y - y) < 11) ok = false; }); return ok;
}
function put(x, y, th) {
  if (!canPut(x, y)) return null;
  for (let i = I.length; i--;) if (MO(I[i].k).deco && hypot(I[i].x - x, I[i].y - y) < 24) I.splice(i, 1);      // 木や 車は どいてもらう
  const d = dom(x, y, th, hue++ % HUES); D.push(d); inGrid(d); if (scene === 'play') SND.put(); return d;
}
function penDown(x, y) { pen = { x, y, x0: x, y0: y, prev: null, first: true }; let b = 32; near(x, y, 32, d => { const l = hypot(d.x - x, d.y - y); if (l < b) { b = l; pen.x = d.x; pen.y = d.y; pen.first = false; } }); }
function penTo(x, y) {
  for (let n = 0; n < 400; n++) {
    const dx = x - pen.x, dy = y - pen.y, l = hypot(dx, dy); if (l < GAP) return; const ux = dx / l, uy = dy / l, th = atan2(uy, ux);
    if (pen.first) { pen.first = false; pen.prev = put(pen.x, pen.y, th); pen.ux = ux; pen.uy = uy; }
    if (pen.prev && pen.ux !== undefined && ux * pen.ux + uy * pen.uy > -.5) pen.prev.th = atan2(uy + pen.uy, ux + pen.ux);      // 曲がり角は ななめに
    pen.x += ux * GAP; pen.y += uy * GAP; pen.prev = put(pen.x, pen.y, th); pen.ux = ux; pen.uy = uy;
  }
}
const draw = line => { penDown(...line[0]); for (const p of line.slice(1)) penTo(...p); pen = null; };
const KATA = {     // ポンと 押すだけの 形
  uzu: (x, y) => Array.from({ length: 90 }, (_, i) => { const a = i * .17, r = 12 + a * 6.2; return [x + cos(a) * r, y + sin(a) * r]; }),
  heart: (x, y) => Array.from({ length: 61 }, (_, i) => { const t = i / 60 * 2 * PI, X = 16 * sin(t) ** 3, Y = -(13 * cos(t) - 5 * cos(2 * t) - 2 * cos(3 * t) - cos(4 * t)); return [x + (X + Y) * 4.4, y + (Y - X) * 4.4]; }),
  hoshi: (x, y) => Array.from({ length: 11 }, (_, i) => { const a = i * PI / 5 - HALF - PI / 4, r = i % 2 ? 46 : 104; return [x + cos(a) * r, y + sin(a) * r]; }),
};

// ---- おまかせ：大都市を 一瞬で 作る ----
function omakase() {
  const S = M.size, rows = 6, cols = 5, c = [], deck = []; while (deck.length < 40) deck.push(...SHIKAKE.map(k => [rnd(), k]).sort((a, b) => a[0] - b[0]).map(a => a[1]), 'ie', 'biru', 'big', 'tower');
  for (let r = 0; r < rows; r++) for (let q = 0; q < cols; q++) { const i = r % 2 ? cols - 1 - q : q; c.push([90 + i * (S - 180) / (cols - 1) + rr(-22, 22), 80 + r * (S - 160) / (rows - 1) + rr(-18, 18)]); }
  if (rnd() < .5) c.forEach(p => p.reverse());
  const way = []; for (let i = 0; i < c.length - 1; i++) { const a = c[max(0, i - 1)], b = c[i], d = c[i + 1], e = c[min(c.length - 1, i + 2)]; for (let n = 0; n < 12; n++) { const t = n / 12; way.push([0, 1].map(j => .5 * (2 * b[j] + (d[j] - a[j]) * t + (2 * a[j] - 5 * b[j] + 4 * d[j] - e[j]) * t * t + (3 * b[j] - a[j] - 3 * d[j] + e[j]) * t * t * t))); } } way.push(c[c.length - 1]);
  let n = 0; c.forEach((p, i) => {
    if (!i) return; if (i % 7 === 4) { p.kata = pick(['uzu', 'heart', 'hoshi']); return; }
    const k = deck[n++], nx = c[min(i + 1, c.length - 1)], dx = nx[0] - c[i - 1][0], dy = nx[1] - c[i - 1][1]; let d = k === 'big' ? (abs(dx) > abs(dy) ? 0 : 1) : floor(rnd() * 4);
    if (k === 'taihou') d = [0, 1, 2, 3].find(q => inBoard(p[0] + AX[q][0] * CANNON, p[1] + AX[q][1] * CANNON, 20)) ?? 0;
    if (k === 'densha') d = [0, 1, 2, 3].reduce((b, q) => { const l = (AX[q][0] * (S / 2 - p[0]) + AX[q][1] * (S / 2 - p[1])); return l > b[1] ? [q, l] : b; }, [0, -1e9])[0];
    const e = item(k, round(clamp(p[0], 56, S - 56)), round(clamp(p[1], 56, S - 56)), d); if (k === 'densha') { e.x = round(clamp(e.x, 120, S - 120)); e.y = round(clamp(e.y, 120, S - 120)); }
    if (!I.some(o => pts(o).some(a => pts(e).some(b => hypot(a.x - b.x, a.y - b.y) < MO(k).r + MO(o.k).r + 14)))) I.push(e);
  });
  draw(way); for (const p of c) if (p.kata) draw(KATA[p.kata](clamp(p[0], 115, S - 115), clamp(p[1], 115, S - 115)));
  deco();
}

// ================= たおれる しくみ =================
const total = () => I.filter(e => !MO(e.k).deco).length, fallen = () => I.filter(e => !MO(e.k).deco && e.st).length;
// e に 何かが 当たった。(dx,dy) は 押された 向き、(sx,sy) は 押した物の 場所
function hit(e, dx, dy, sx = e.x - dx, sy = e.y - dy) {
  if (e.st) return; const l = hypot(dx, dy) || 1; dx /= l; dy /= l; calmT = 0; count++; const k = e.k;
  if (!k) {       // ドミノ
    SND.tick(); const ux = cos(e.th), uy = sin(e.th); let s = dx * ux + dy * uy, side = abs(s) < .35; if (side) s = (e.x - sx) * ux + (e.y - sy) * uy || 1; s = s < 0 ? -1 : 1;
    e.st = 1; e.Fx = ux * s; e.Fy = uy * s; e.va = min(MAXSPEED, FAST + count / 35); e.hitS = false;
    if (side) { let b = null, bl = 30; near(e.x, e.y, 30, d => { if (d.st || d === e) return; const X = d.x - e.x, Y = d.y - e.y, f = -(X * e.Fx + Y * e.Fy); if (f > 5 && f < bl && abs(X * e.Fy - Y * e.Fx) < 16) { b = d; bl = f; } }); if (b) hit(b, -e.Fx, -e.Fy, e.x, e.y); }      // 横から 当たると 両方に 分かれる
    return;
  }
  const o = MO(k), q = o.deco ? 0 : o.r + 30; if (q) { SND.don(.15); later(.1, () => ring(e.x0 ?? e.x, e.y0 ?? e.y, q)); }
  e.x0 = e.x; e.y0 = e.y; const u = AX[e.d]; let F = AX.reduce((b, a) => a[0] * dx + a[1] * dy > b[0] * dx + b[1] * dy ? a : b);
  if (isBig(e)) F = (s => [u[0] * s, u[1] * s])(dx * u[0] + dy * u[1] < 0 ? -1 : 1);
  e.Fx = F[0]; e.Fy = F[1]; e.st = 1; e.va = 1.5; e.t = 0;
  if (k === 'tama') { e.st = 3; e.Fx = dx; e.Fy = dy; SND.goro(); }
  if (k === 'kanransha') { e.st = 3; const s = dx * u[0] + dy * u[1] < 0 ? -1 : 1; e.Fx = u[0] * s; e.Fy = u[1] * s; SND.goro(); }
  if (k === 'densha') { e.st = 3; e.v = 60; e.Fx = u[0]; e.Fy = u[1]; SND.pa(); }
  if (k === 'ahiru') { e.st = 3; e.Fx = dx; e.Fy = dy; e.n = 5; hop(e); }
  if (k === 'taihou') { e.st = 2; later(.3, () => { SND.boom(); e.kick = time; puff(e.x + u[0] * 34, e.y + u[1] * 34, 30, 8, 50); shell(e.x, e.y, e.x + u[0] * CANNON, e.y + u[1] * CANNON, 0); }); }
  if (k === 'hanabi') { e.st = 2; SND.hyu(); later(.25, () => { e.off = 1; fire(e.x, e.y); }); }
  if (k === 'tank') later(.3, () => { SND.zaba(); wave(e.x, e.y, BOOM, 1); for (let i = 0; i < 50; i++) bit(e.x, e.y, 70, rr(-150, 150), rr(-150, 150), rr(60, 260), pick(['#35c3e8', '#a8ecff', '#fff']), rr(5, 11)); });
  if (k === 'shiro') { e.st = 2; SND.hyu(); later(.2, () => { e.off = 1; SND.boom(); shake = 14; AX.forEach(a => shell(e.x, e.y, e.x + a[0] * 270, e.y + a[1] * 270, 1)); burst(e.x, e.y, 90, 50); }); }
}
// まっすぐ 前を なぎたおす： (x,y) から (Fx,Fy) へ 長さ reach、はば hw
function sweep(x, y, Fx, Fy, reach, hw, me) {
  let any = false; const n = ceilR(reach);
  near(x + Fx * reach / 2, y + Fy * reach / 2, n, d => {
    if (d.st || d === me) return; const X = d.x - x, Y = d.y - y, f = X * Fx + Y * Fy; if (f < 1) return; const c = abs(cos(d.th) * Fx + sin(d.th) * Fy), s = max(0, 1 - c * c) ** .5; if (f - DT / 2 * c - DW / 2 * s > reach) return;
    if (abs(X * Fy - Y * Fx) < hw + DT / 2 * s + DW / 2 * c + 5) { hit(d, Fx, Fy, x, y); any = true; }
  });
  for (const e of I) { if (e.st || e === me) continue; const r = MO(e.k).r, rf = isBig(e) ? (abs(AX[e.d][0] * Fx + AX[e.d][1] * Fy) > .7 ? 9 : r) : r; for (const p of pts(e)) { const X = p.x - x, Y = p.y - y, f = X * Fx + Y * Fy; if (f > 0 && f - rf < reach && abs(X * Fy - Y * Fx) < hw + r - 3) { hit(e, Fx, Fy, x, y); any = true; break; } } }
  return any;
}
const ceilR = r => r / 2 + 50;
function ring(x, y, R) {      // まわりを 外向きに たおす
  near(x, y, R, d => { if (!d.st && hypot(d.x - x, d.y - y) < R) hit(d, d.x - x, d.y - y, x, y); });
  for (const e of I) if (!e.st) for (const p of pts(e)) if (hypot(p.x - x, p.y - y) < R + MO(e.k).r * .7) { hit(e, p.x - x, p.y - y, x, y); break; }
}
const wave = (x, y, R, water = 0) => movers.push({ t: 'wave', x, y, r: 10, R, water });
const shell = (x, y, X, Y, to) => movers.push({ t: 'shell', x0: x, y0: y, x, y, X, Y, z: 40, s: 0, to, a: 0 });
function fire(x, y) { SND.boom(); shake = max(shake, 9); wave(x, y, BOOM); for (let i = 0; i < 5; i++) { const X = x + rr(-110, 110), Y = y + rr(-110, 110), z = rr(150, 300); later(.1 + i * .17, () => { burst(X, Y, z, 34); SND.boom(); }); } }
function hop(e) { e.t = 0; e.n--; SND.ga(); let X = e.x + e.Fx * 95, Y = e.y + e.Fy * 95; if (!inBoard(X, Y, 25)) { const c = M.size / 2, l = hypot(c - e.x, c - e.y) || 1; e.Fx = (c - e.x) / l; e.Fy = (c - e.y) / l; X = e.x + e.Fx * 95; Y = e.y + e.Fy * 95; } e.ax = e.x; e.ay = e.y; e.bx = X; e.by = Y; }

const bit = (x, y, z, vx, vy, vz, c, s, t = 1.1) => { if (bits.length < 600) bits.push({ x, y, z, vx, vy, vz, c, s, t, r: rr(0, 6) }); };
const puff = (x, y, z, n, v) => { for (let i = 0; i < n; i++) bit(x, y, z, rr(-v, v), rr(-v, v), rr(5, 50), '', rr(7, 15), rr(.35, .7)); };
const PARTY = ['#f5384b', '#ffc928', '#3fa7ff', '#17b890', '#ff5fa8', '#fff'];
const burst = (x, y, z, n) => { const c = [pick(PARTY), pick(PARTY)]; for (let i = 0; i < n; i++) { const a = rnd() * 2 * PI, b = rr(-1, 1), v = rr(90, 230), q = (1 - b * b) ** .5; bit(x, y, z, cos(a) * q * v, sin(a) * q * v, b * v + 60, c[i % 2], rr(5, 9)); } };
const roll = e => { if (inBoard(e.x, e.y, -10)) return; e.vz = (e.vz || 0) - 900 / 60; e.z += e.vz / 60; if (e.z < -500) { e.st = 2; e.off = 1; e.vz = 0; } };      // 町の はしから ヒューッと 落ちる

function step(dt) {
  time += dt; let busy = false;
  for (let i = tasks.length; i--;) if (tasks[i] && tasks[i].t <= time) { const f = tasks[i].f; tasks.splice(i, 1); f(); } if (tasks.length) busy = true;
  for (const d of D) if (d.st === 1) {
    busy = true; d.va += 26 * sin(d.a) * dt; d.a += d.va * dt; if (sweep(d.x, d.y, d.Fx, d.Fy, DH * sin(min(d.a, HALF)) + DT / 2, DW / 2, d)) d.hitS = true;
    const end = d.hitS ? 1.33 : HALF; if (d.a >= end) { d.a = end; d.st = 2; }
  }
  for (const e of I) if (e.st === 1) {        // 建物が たおれる
    busy = true; const o = MO(e.k), h = o.h, r = isBig(e) ? 9 : o.r; e.va += 420 / (h + 30) * sin(e.a + .12) * 4 * dt; e.a += e.va * dt; sweep(e.x, e.y, e.Fx, e.Fy, r + h * sin(min(e.a, HALF)), o.r, e);
    if (e.a >= HALF) { e.a = HALF; if (e.va > 1.6) { if (!e.t) { const v = h / 235; if (!o.deco) { SND.don(v); shake = max(shake, 3 + v * 14); for (let i = 0; i < h / 9; i++) puff(e.x + e.Fx * rr(r, h + r), e.y + e.Fy * rr(r, h + r), 6, 1, 40); for (let i = 0; i < h / 8; i++) bit(e.x + e.Fx * rr(r, h), e.y + e.Fy * rr(r, h), 20, rr(-90, 90), rr(-90, 90), rr(80, 260), o.p[0][6], rr(5, 11)); } e.t = 1; } e.va *= -.22; } else e.st = 2; }
  } else if (e.st === 3) {                    // 動く しかけ
    busy = true; e.t += dt; const k = e.k;
    if (k === 'tama' || k === 'kanransha') { const v = k === 'tama' ? 520 : 430; e.x += e.Fx * v * dt; e.y += e.Fy * v * dt; e.a += v * dt / (k === 'tama' ? 25 : 58); if (e.z > -5) { near(e.x, e.y, 40, d => { if (!d.st && hypot(d.x - e.x, d.y - e.y) < 36) hit(d, e.Fx, e.Fy, e.x, e.y); }); for (const o of I) if (!o.st) for (const p of pts(o)) if (hypot(p.x - e.x, p.y - e.y) < MO(o.k).r + 22) { hit(o, e.Fx, e.Fy, e.x, e.y); break; } } roll(e); }
    if (k === 'densha') { e.v = min(820, e.v + 900 * dt); e.x += e.Fx * e.v * dt; e.y += e.Fy * e.v * dt; if (e.z > -5) { near(e.x, e.y, 40, d => { if (!d.st && hypot(d.x - e.x, d.y - e.y) < 36) hit(d, e.Fx, e.Fy, e.x, e.y); }); for (const o of I) if (!o.st) for (const p of pts(o)) if (hypot(p.x - e.x, p.y - e.y) < MO(o.k).r + 20) { hit(o, e.Fx, e.Fy, e.x, e.y); break; } if (rnd() < .2) puff(e.x, e.y, 42, 1, 20); } roll(e); }
    if (k === 'ahiru') { const t = min(1, e.t / .4); e.x = e.ax + (e.bx - e.ax) * t; e.y = e.ay + (e.by - e.ay) * t; e.z = 4 * 62 * t * (1 - t); if (t === 1) { e.z = 0; SND.don(.35); shake = max(shake, 5); ring(e.x, e.y, 58); puff(e.x, e.y, 4, 8, 90); if (e.n) hop(e); else e.st = 2; } }
  }
  for (let i = movers.length; i--;) { const m = movers[i]; busy = true;
    if (m.t === 'wave') { m.r += 430 * dt; ring(m.x, m.y, min(m.r, m.R)); if (m.r > m.R) movers.splice(i, 1); }
    else { m.s += dt / .75; const s = min(1, m.s); m.x = m.x0 + (m.X - m.x0) * s; m.y = m.y0 + (m.Y - m.y0) * s; m.z = 40 * (1 - s) + 4 * 190 * s * (1 - s); m.a += dt * 11; if (rnd() < .3) puff(m.x, m.y, m.z, 1, 8); if (s === 1) { movers.splice(i, 1); SND.boom(); shake = max(shake, 9); if (inWater(m.x, m.y)) { SND.zaba(); for (let n = 0; n < 24; n++) bit(m.x, m.y, 5, rr(-60, 60), rr(-60, 60), rr(100, 320), '#a8ecff', rr(5, 10)); } else burst(m.x, m.y, 20, 30); wave(m.x, m.y, 78); } }
  }
  for (let i = bits.length; i--;) { const b = bits[i]; b.t -= dt; if (b.t <= 0) { bits.splice(i, 1); continue; } if (b.c) b.vz -= 480 * dt; b.x += b.vx * dt; b.y += b.vy * dt; b.z += b.vz * dt; if (b.z < 0 && inBoard(b.x, b.y, 0)) { b.z = 0; b.vz *= -.4; b.vx *= .6; b.vy *= .6; } }
  if (run === 1) {
    calmT = busy ? 0 : calmT + dt; for (const n of [100, 300, 500, 800, 1200]) if (fed < n && count >= n) { fed = n; ban(n + '個！'); SND.hey(); }
    if (calmT > .5) finish();
  }
}

// ================= 押す・終わる =================
function push(d, by) {      // ドミノを ツン
  if (!d || d.st) return; let Fx, Fy; if (d.k) { Fx = AX[d.d][0]; Fy = AX[d.d][1]; } else {
    Fx = cos(d.th); Fy = sin(d.th); const has = s => { let n = 0; near(d.x, d.y, 34, o => { if (o === d || o.st) return; const f = ((o.x - d.x) * Fx + (o.y - d.y) * Fy) * s; if (f > 8 && f < 32 && abs((o.x - d.x) * Fy - (o.y - d.y) * Fx) < 18) n++; }); for (const e of I) if (!e.st && over(e, d.x + Fx * s * 28, d.y + Fy * s * 28, 3)) n++; return n; }; if (!has(1) && has(-1)) { Fx = -Fx; Fy = -Fy; } }
  pokeAt = { x: d.x - Fx * 14, y: d.y - Fy * 14, t: time, Fx, Fy }; if (!run) { run = 1; fed = 0; count = 0; note = 0; hint = false; touched = false; } run = 1; calmT = 0; SND.tun(); later(.13, () => hit(d, Fx, Fy)); buttons();
}
function go() {
  if (run === 2) { if (mode === 'auto') load('auto', 0); else standUp(); return; }
  if (run) return; if (!D.length) { ban('まずなぞろう！'); SND.no(); return; } push(D.find(d => !d.st));
}
function finish() {
  run = 2; if (scene === 'title') { loop = time + 2; return; } if (count > save.max) save.max = count;
  if (mode !== 'st') { ban(total() && fallen() === total() ? (D.every(d => d.st) ? "全部たおれた！" : "建物全部たおれた！") : count + '個！'); SND.fan(); keep(); party(); buttons(); return; }
  const a = total(), b = fallen(), n = D.length, s = b === a ? (n <= M.par ? 3 : 2) : b * 2 >= a ? 1 : 0;
  save.st[st] = max(save.st[st] || 0, s); if (b === a) save.best[st] = min(save.best[st] || 1e9, n); keep();
  $('endT').textContent = b === a ? '全部たおれた！' : 'あと' + (a - b) + 'つ！'; $('stars').innerHTML = stars(s); $('endD').textContent = 'ドミノ ' + n + '個' + (s === 2 ? '。' + M.par + '個までで星3つ' : '');
  $('btns').innerHTML = b === a ? `<button type="button" class="y" data-b="next">${st < 5 ? '次の町' : 'おまかせ大都市'}<kbd>Enter</kbd></button><button type="button" data-b="again">もう一回<kbd>R</kbd></button>` : `<button type="button" class="y" data-b="again">直して続ける<kbd>R</kbd></button><button type="button" data-b="otehon">お手本を見る</button><button type="button" data-b="next">次の町</button>`;
  $('end').hidden = false; if (b === a) { SND.fan(); party(); } else SND.hey(); buttons();
}
const party = () => { for (let i = 0; i < 6; i++) { const X = rr(.1, .9) * M.size, Y = rr(.1, .9) * M.size; later(i * .15, () => burst(X, Y, rr(120, 260), 34)); } };
const ban = t => { if (scene === 'title') return; const b = $('ban'); b.classList.remove('on'); b.textContent = t; void b.offsetWidth; b.classList.add('on'); };

// ================= 絵 =================
const HUES = 72, hex = {}, memo = new Map();
const rgb = c => hex[c] || (hex[c] = c.length === 4 ? [...c.slice(1)].map(v => parseInt(v + v, 16)) : [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16)));
function shade(c, l) { const q = round(l * 24), k = c + q; let v = memo.get(k); if (!v) { const f = q / 24; v = 'rgb(' + rgb(c).map(n => round(f > 1 ? n + (255 - n) * (f - 1) : n * f)).join() + ')'; memo.set(k, v); } return v; }
const NIJI = Array.from({ length: HUES }, (_, i) => { const h = i * 360 / HUES, f = n => { const k = (n + h / 30) % 12, l = .57, a = .43 * .95; return round(255 * (l - a * max(-1, min(k - 3, 9 - k, 1)))).toString(16).padStart(2, '0'); }; return '#' + f(0) + f(8) + f(4); });
const KURUMA = ['#f5384b', '#3fa7ff', '#ffc928', '#17b890', '#fff'];
// いま 描いている 物の 置き方：場所、向き、たおれぐあい
const T = { x: 0, y: 0, z: 0, c: 1, s: 0, ca: 1, sa: 0, Fx: 1, Fy: 0, r: 0 };
function pose(x, y, z, c, s, a, Fx, Fy, r) { T.x = x; T.y = y; T.z = z; T.c = c; T.s = s; T.ca = cos(a); T.sa = sin(a); T.Fx = Fx; T.Fy = Fy; T.r = r; }
function at(lx, ly, lz) { const X = lx * T.c - ly * T.s, Y = lx * T.s + ly * T.c, f = X * T.Fx + Y * T.Fy, g2 = f - T.r, q = T.r + g2 * T.ca + lz * T.sa - f; return [T.x + X + T.Fx * q, T.y + Y + T.Fy * q, T.z + lz * T.ca - g2 * T.sa]; }
function nor(a, b, c) { const X = a * T.c - b * T.s, Y = a * T.s + b * T.c, f = X * T.Fx + Y * T.Fy, q = f * T.ca + c * T.sa - f; return [X + T.Fx * q, Y + T.Fy * q, c * T.ca - f * T.sa]; }
const lit = n => .66 + .46 * max(0, -.35 * n[0] + .42 * n[1] + .84 * n[2]) + (n[0] < 0 ? .04 : 0), seen = n => n[0] + n[1] + 1.06 * n[2] > .001;
function poly(ps, c) { g.fillStyle = c; g.beginPath(); for (let i = 0; i < ps.length; i++) { const p = ps[i], X = (p[0] - p[1]) * .8, Y = (p[0] + p[1]) * .45 - p[2] * .85; i ? g.lineTo(X, Y) : g.moveTo(X, Y); } g.closePath(); g.fill(); }
// 箱。面は 6つ：向き、左上、右上、右下、左下（外から 見て）
const FACE = [[[1, 0, 0], [1, 1, 1], [1, 0, 1], [1, 0, 0], [1, 1, 0]], [[0, 1, 0], [0, 1, 1], [1, 1, 1], [1, 1, 0], [0, 1, 0]], [[-1, 0, 0], [0, 0, 1], [0, 1, 1], [0, 1, 0], [0, 0, 0]], [[0, -1, 0], [1, 0, 1], [0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 0, 1], [0, 0, 1], [1, 0, 1], [1, 1, 1], [0, 1, 1]], [[0, 0, -1], [0, 1, 0], [1, 1, 0], [1, 0, 0], [0, 0, 0]]];
function box(x, y, z, sx, sy, sz, c, paint, e) {
  for (let i = 0; i < 6; i++) { const f = FACE[i], n = nor(...f[0]); if (!seen(n)) continue; const q = []; for (let j = 1; j < 5; j++) q.push(at(x + (f[j][0] - .5) * sx, y + (f[j][1] - .5) * sy, z + f[j][2] * sz)); poly(q, shade(c, lit(n)));
    if (paint && i < 4) { const w = i % 2 ? sx : sy, a = P(...q[0]), b = P(...q[1]), d = P(...q[3]); g.save(); g.transform((b[0] - a[0]) / w, (b[1] - a[1]) / w, (d[0] - a[0]) / sz, (d[1] - a[1]) / sz, a[0], a[1]); PAINT[paint](w, sz, e || {}, i); g.restore(); } }
}
function solid(vs, fs, c) { let mx = 0, my = 0, mz = 0; for (const v of vs) { mx += v[0]; my += v[1]; mz += v[2]; } mx /= vs.length; my /= vs.length; mz /= vs.length;
  for (const f of fs) { const a = vs[f[0]], b = vs[f[1]], d = vs[f[2]], u = [b[0] - a[0], b[1] - a[1], b[2] - a[2]], v = [d[0] - a[0], d[1] - a[1], d[2] - a[2]], n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]], l = (hypot(...n) || 1) * ((a[0] - mx) * n[0] + (a[1] - my) * n[1] + (a[2] - mz) * n[2] < 0 ? -1 : 1); n[0] /= l; n[1] /= l; n[2] /= l; if (seen(n)) poly(f.map(i => vs[i]), shade(c, lit(n))); } }
function pri(x, y, z, r0, r1, h, c, n) { const vs = []; for (let i = 0; i < n; i++) { const a = (i + .5) / n * 2 * PI; vs.push(at(x + cos(a) * r0, y + sin(a) * r0, z), at(x + cos(a) * r1, y + sin(a) * r1, z + h)); } const fs = [Array.from({ length: n }, (_, i) => i * 2), Array.from({ length: n }, (_, i) => i * 2 + 1)]; for (let i = 0; i < n; i++) { const j = (i + 1) % n; fs.push([i * 2, j * 2, j * 2 + 1, i * 2 + 1]); } solid(vs, fs, c); }
function gab(x, y, z, sx, sy, h, c) { const a = sx / 2, b = sy / 2; solid([at(x - a, y - b, z), at(x + a, y - b, z), at(x + a, y + b, z), at(x - a, y + b, z), at(x - a, y, z + h), at(x + a, y, z + h)], [[0, 1, 5, 4], [3, 2, 5, 4], [0, 3, 4], [1, 2, 5], [0, 1, 2, 3]], c); }
const circ = (x, y, r, c, ry = r) => { g.fillStyle = c; g.beginPath(); g.ellipse(x, y, r, ry, 0, 0, 7); g.fill(); };
const INK = '#26203f';
// 壁の 絵。顔は 立っている・びっくり・目が回った の 3つ
const PAINT = {
  mado(w, h) { const n = 3, a = w / n; g.fillStyle = M && M.night ? '#ffe27a' : '#dff3ff'; for (let i = 0; i < n; i++) for (let j = 0; j < 2; j++) g.fillRect(a * i + a * .22, h * (.1 + j * .46), a * .56, h * .3); },
  kao(w, h, e) { const s = min(w, h) / 40, cx = w / 2, cy = h * .46, dx = w * .22; g.lineWidth = 3 * s; g.strokeStyle = INK; g.lineCap = 'round';
    if (e.st === 2) { for (const q of [-1, 1]) { g.beginPath(); for (let t = 0; t < 10; t += .5) g.lineTo(cx + q * dx + cos(t) * t * .62 * s, cy + sin(t) * t * .62 * s); g.stroke(); } g.beginPath(); g.arc(cx, cy + 13 * s, 4 * s, 0, PI); g.stroke(); return; }
    const o = e.st === 1, r = (o ? 7 : 5.4) * s; for (const q of [-1, 1]) { circ(cx + q * dx, cy, r, '#fff'); circ(cx + q * dx, cy, r * (o ? .4 : .62), INK); } if (o || run === 1) circ(cx, cy + 11 * s, 4 * s, INK, (o ? 6 : 3) * s); else { g.beginPath(); g.arc(cx, cy + 7 * s, 5 * s, .2, PI - .2); g.stroke(); } },
  mon(w, h) { g.fillStyle = '#7b4a2a'; g.beginPath(); g.arc(w / 2, h * .55, w * .17, PI, 0); g.lineTo(w * .67, h); g.lineTo(w * .33, h); g.fill(); g.fillStyle = '#8a4bf0'; for (const x of [.12, .74]) g.fillRect(w * x, h * .2, w * .14, h * .3); },
  ten(w, h, e, i) { if (i % 2) return; for (const [x, y] of [[.3, .2], [.7, .2], [.5, .5], [.3, .8], [.7, .8]]) circ(w * x, h * y, 6.5, '#fff'); },
};
let parts = [];
const part = (x, y, z, f, v = 0) => parts.push({ k: x + y + z * .05 + v, f });
function setPose(e) { const a = AX[e.d]; pose(e.x, e.y, e.z, a[0], a[1], e.st === 1 || e.st === 2 ? e.a : 0, e.Fx, e.Fy, isBig(e) ? 9 : MO(e.k).r); }
function shadow(x, y, r, h, Fx, Fy, a, rf) {        // 影は 右おくへ のびる
  const fx = x + Fx * (rf + (h * sin(a))) * (a ? 1 : 0), fy = y + Fy * (rf + h * sin(a)) * (a ? 1 : 0), z = h * cos(a) * .5; const X = a ? fx : x, Y = a ? fy : y; g.beginPath(); const q = [[x, y, 0], [X, Y, z]].flatMap(([u, v, s]) => [[-r, -r], [r, -r], [r, r], [-r, r]].map(p => P(u + p[0] + s, v + p[1] - s, 0)));
  q.sort((m, n) => m[0] - n[0] || m[1] - n[1]); const cr = (o, p, t) => (p[0] - o[0]) * (t[1] - o[1]) - (p[1] - o[1]) * (t[0] - o[0]), half = s => { const r2 = []; for (const p of s) { while (r2.length > 1 && cr(r2[r2.length - 2], r2[r2.length - 1], p) <= 0) r2.pop(); r2.push(p); } r2.pop(); return r2; }; [...half(q), ...half(q.slice().reverse())].forEach((p, i) => i ? g.lineTo(...p) : g.moveTo(...p)); g.fill();
}
function shade1(e) { const o = MO(e.k); if (e.off || e.z < -5) return; if (e.k === 'densha') { for (const p of pts(e)) shadow(p.x, p.y, 20, 24, 1, 0, 0, 0); return; } shadow(e.x, e.y, isBig(e) ? 20 : o.r * .9, e.k === 'ahiru' || e.k === 'tama' ? 34 : e.k === 'kanransha' ? 60 : o.h, e.Fx, e.Fy, e.st === 1 || (e.st === 2 && !o.go) ? e.a : 0, 0); }
// 物を 部品に 分けて ならべる（あとで おくから 順に 描く）
function parcel(e) {
  if (e.off) return; const o = MO(e.k), k = e.k, u = AX[e.d]; if (!o.go || k === 'shiro' || k === 'hanabi') {
    for (const p of o.p) { setPose(e); const c = at(p[1], p[2], p[3] + 15); part(c[0], c[1], c[2] + p[3] * .2, () => { setPose(e); if (p[0] === 'box') box(p[1], p[2], p[3], p[4], p[5], p[6], p[7] === 'c' ? KURUMA[e.c % 5] : p[7], p[8], e); else if (p[0] === 'pri') pri(...p.slice(1)); else gab(...p.slice(1)); }); }
    if (o.kado) for (const s of [[-1, -1], [1, -1], [-1, 1], [1, 1]]) part(e.x + s[0] * 38, e.y + s[1] * 38, 0, () => { pose(e.x + s[0] * 38, e.y + s[1] * 38, 0, 1, 0, 0, 1, 0, 0); pri(0, 0, 0, 13, 13, 62, '#f2edfb', 10); pri(0, 0, 62, 17, 1, 30, '#8a4bf0', 10); }, s[0] + s[1] > 0 ? 12 : 0); return; }
  if (k === 'densha') { pts(e).forEach((p, i) => part(p.x, p.y, 0, () => { pose(p.x, p.y, e.z, u[0], u[1], 0, 1, 0, 0); box(0, 0, 4, 42, 28, 30, i ? '#fff' : '#17b890', 0); box(0, 0, 14, 42.5, 28.5, 10, '#26406b', 0); box(0, 0, 34, 38, 24, 4, '#17b890', 0); if (!i) { box(21, 0, 8, 2, 20, 5, '#ffe27a', 0); pri(8, 0, 38, 4, 5, 10, '#26203f', 8); } })); return; }
  if (k === 'taihou') { part(e.x, e.y, 0, () => { pose(e.x, e.y, 0, u[0], u[1], 0, 1, 0, 0); const b = e.kick && time - e.kick < .3 ? -9 : 0; const tube = () => { const vs = [], n = 10; for (let i = 0; i < n; i++) { const a = i / n * 2 * PI, y = cos(a), z = sin(a); vs.push(at(-20 + b, y * 15, 27 + z * 15), at(36 + b, y * 11, 42 + z * 11)); } const fs = [Array.from({ length: n }, (_, i) => i * 2), Array.from({ length: n }, (_, i) => i * 2 + 1)]; for (let i = 0; i < n; i++) { const j = (i + 1) % n; fs.push([i * 2, j * 2, j * 2 + 1, i * 2 + 1]); } solid(vs, fs, '#4a4668'); const m = P(...at(36.5 + b, 0, 42)); if (e.d < 2) circ(m[0], m[1], 7, '#15122a'); }; box(-3, -18, 0, 34, 7, 24, '#f5384b', 0); tube(); box(-3, 18, 0, 34, 7, 24, '#f5384b', 0); }); return; }
  if (k === 'tama') { part(e.x, e.y, 0, () => { const p = P(e.x, e.y, e.z + 25), c = '#f5384b'; circ(p[0], p[1], 25, c); g.save(); g.beginPath(); g.arc(p[0], p[1], 25, 0, 7); g.clip(); const s = P(e.Fx, e.Fy, 0), m = hypot(...s), a = (e.a % (2 * PI)); g.fillStyle = '#fff'; for (let i = 0; i < 4; i++) { const t = a + i * HALF; if (cos(t) < -.1) continue; circ(p[0] + s[0] / m * sin(t) * 24, p[1] + s[1] / m * sin(t) * 24, 9 * max(.25, cos(t)), '#fff', 9); } g.globalAlpha = .22; circ(p[0] + 12, p[1] + 13, 25, '#000'); g.globalAlpha = .5; circ(p[0] - 9, p[1] - 11, 6, '#fff'); g.restore(); }); return; }
  if (k === 'kanransha') { const mv = e.st === 3, F = mv ? [e.Fx, e.Fy] : u, R = 54, cz = mv ? 58 : 70; part(e.x, e.y, 0, () => { const q = (a, r) => P(e.x + F[0] * cos(a) * r, e.y + F[1] * cos(a) * r, e.z + cz + sin(a) * r), ln = (a, b, w, c) => { g.lineWidth = w; g.strokeStyle = c; g.lineCap = 'round'; g.beginPath(); g.moveTo(...a); g.lineTo(...b); g.stroke(); };
      const rot = mv ? -e.a : time * .4, m = q(0, 0); if (!mv) for (const s of [-1, 1]) ln(P(e.x + F[0] * s * 26, e.y + F[1] * s * 26, 0), m, 6, '#8a4bf0');
      for (const [w, c, r] of [[7, '#fff', R], [3, '#ff5fa8', R - 12]]) { g.lineWidth = w; g.strokeStyle = c; g.beginPath(); for (let i = 0; i <= 32; i++) g.lineTo(...q(i / 32 * 2 * PI, r)); g.stroke(); }
      for (let i = 0; i < 8; i++) { const a = rot + i * PI / 4, p = q(a, R); ln(m, p, 2.5, '#fff'); circ(p[0], p[1] + 3, 9.5, PARTY[i % 5]); circ(p[0], p[1] + 1, 4, '#fff'); } circ(m[0], m[1], 8, '#ffc928'); }); return; }
  if (k === 'ahiru') part(e.x, e.y, 0, () => { const p = P(e.x, e.y, e.z), f = e.st ? (sign(e.Fx - e.Fy) || 1) : (e.d === 1 || e.d === 2 ? -1 : 1), sq = e.st === 3 ? 1 + .12 * cos(min(1, e.t / .4) * 2 * PI) : 1; g.save(); g.translate(p[0], p[1]); g.scale(f / sq * 1.05, sq * 1.05); circ(-2, -17, 31, '#f0ac00', 20); circ(-3, -20, 30, '#ffd52e', 18); g.fillStyle = '#ffd52e'; g.beginPath(); g.moveTo(-26, -24); g.lineTo(-41, -40); g.lineTo(-14, -34); g.fill(); circ(12, -46, 19, '#ffd52e'); circ(-8, -20, 15, '#f7bd12', 9); g.fillStyle = '#ff7a1a'; g.beginPath(); g.ellipse(33, -43, 11, 5, .1, 0, 7); g.fill(); if (e.st === 2) { g.strokeStyle = INK; g.lineWidth = 2.5; g.beginPath(); for (let t = 0; t < 10; t += .5) g.lineTo(18 + cos(t) * t * .6, -51 + sin(t) * t * .6); g.stroke(); } else { circ(18, -51, 4.6, INK); circ(19.5, -52.5, 1.6, '#fff'); } g.restore(); });
}
function domino(d) { const c = cos(d.th), s = sin(d.th); pose(d.x, d.y, 0, c, s, d.a, d.Fx, d.Fy, DT / 2); box(0, 0, 0, DT, DW, DH, NIJI[d.c % HUES], 0); }
function flat(x, y, w, h, c) { poly([[x, y, 0], [x + w, y, 0], [x + w, y + h, 0], [x, y + h, 0]], c); }
function board() {
  const S = M.size, n = M.night, C = n ? { top: '#3d3a78', tile: '#4a478c', road: '#2a2757', line: '#ffe27a', l: '#2c2960', r: '#211e4c', w: '#1f7fc4', w2: '#1a62a0' } : { top: '#f6ead0', tile: '#fdf6e4', road: '#7d8296', line: '#fff', l: '#f08a3c', r: '#d06a26', w: '#35b9e6', w2: '#2797c6' };
  poly([[0, S, 0], [S, S, 0], [S, S, -46], [0, S, -46]], C.l); poly([[S, 0, 0], [S, S, 0], [S, S, -46], [S, 0, -46]], C.r); flat(0, 0, S, S, C.top);
  const t = S / 10; for (let i = 0; i < 10; i++) for (let j = i % 2; j < 10; j += 2) flat(i * t, j * t, t, t, C.tile);
  for (const x of M.rx) flat(x - 29, 0, 58, S, C.road); for (const y of M.ry) flat(0, y - 29, S, 58, C.road);
  for (let i = 12; i < S; i += 40) { for (const x of M.rx) if (!M.ry.some(y => abs(y - i - 10) < 42)) flat(x - 2, i, 4, 20, C.line); for (const y of M.ry) if (!M.rx.some(x => abs(x - i - 10) < 42)) flat(i, y - 2, 20, 4, C.line); }
  for (const w of M.mizu) { flat(w[0], w[1], w[2], w[3], C.w); flat(w[0], w[1], w[2], 9, C.w2); flat(w[0], w[1], 9, w[3], C.w2); }
  g.lineWidth = 3; g.strokeStyle = n ? '#63b6ee' : '#a8ecff'; g.lineCap = 'round'; g.beginPath(); for (const w of M.mizu) for (let i = 0; i < w[2] * w[3] / 3200; i++) { const x = w[0] + 22 + (i * 67) % (w[2] - 44), y = w[1] + 22 + (i * 151) % (w[3] - 44), b = sin(time * 1.5 + i) * 5; g.moveTo(...P(x + b, y - b - 8, 0)); g.lineTo(...P(x + b + 9, y - b - 17, 0)); } g.stroke();
  for (const e of I) if (e.k === 'densha') { const u = AX[e.d], x = e.x0 ?? e.x, y = e.y0 ?? e.y, a = -112, b = u[0] ? (u[0] > 0 ? S - x : x) : (u[1] > 0 ? S - y : y); for (let l = a; l < b - 5; l += 17) { const X = x + u[0] * l, Y = y + u[1] * l; flat(X - (u[0] ? 3 : 15), Y - (u[0] ? 15 : 3), u[0] ? 6 : 30, u[0] ? 30 : 6, '#a5683c'); } g.lineWidth = 3.5; g.strokeStyle = '#565a72'; for (const s of [-9, 9]) { g.beginPath(); g.moveTo(...P(x + u[0] * a + abs(u[1]) * s, y + u[1] * a + abs(u[0]) * s, 0)); g.lineTo(...P(x + u[0] * b + abs(u[1]) * s, y + u[1] * b + abs(u[0]) * s, 0)); g.stroke(); } }
}
function target(x, y, d, al = 1) { const u = AX[d], r = 30 + sin(time * 5) * 3; g.globalAlpha = al; g.strokeStyle = '#f5384b'; for (const q of [r, r * .5]) { g.lineWidth = 5; g.beginPath(); for (let i = 0; i <= 24; i++) g.lineTo(...P(x + u[0] * CANNON + cos(i / 12 * PI) * q, y + u[1] * CANNON + sin(i / 12 * PI) * q, 0)); g.stroke(); } g.globalAlpha = 1; }
function paintParts() { parts.sort((a, b) => a.k - b.k); for (const p of parts) p.f(); parts = []; }

const hover = () => { const w = ground(mouse.x, mouse.y, 14); let b = null, l = 40; near(w.x, w.y, 40, d => { const q = hypot(d.x - w.x, d.y - w.y); if (!d.st && q < l) { l = q; b = d; } }); if (!b) for (const e of I) if (!e.st && !MO(e.k).deco && over(e, w.x, w.y, 8)) b = e; return b; };
const placeAt = () => { const w = ground(mouse.x, mouse.y), r = MO(tool).r, S = M.size; return item(tool, round(clamp(w.x, r + 4, S - r - 4)), round(clamp(w.y, r + 4, S - r - 4)), turn); };
const canItem = e => pts(e).every(p => inBoard(p.x, p.y, 18) && !inWater(p.x, p.y, 20)) && !I.some(o => !MO(o.k).deco && pts(o).some(a => pts(e).some(b => abs(a.x - b.x) < MO(e.k).r + MO(o.k).r + 2 && abs(a.y - b.y) < MO(e.k).r + MO(o.k).r + 2)));
function render() {
  g = main; g.setTransform(DPR, 0, 0, DPR, 0, 0); const n = M.night; g.fillStyle = n ? '#161338' : '#ffc928'; g.fillRect(0, 0, W, H);
  if (n) { for (let i = 0; i < 70; i++) circ((i * 397.3) % W, (i * 211.7) % H, 1 + i % 3 * .6, i % 4 ? '#8f8bd6' : '#ffe27a'); } else { g.fillStyle = '#ffbd0a'; for (let i = 0; i < 9; i++) circ(W * ((i * .37) % 1), H * ((i * .61 + .1) % 1), 50 + i * 17 % 90, '#ffbf12'); }
  const sh = calm ? 0 : shake; g.translate(W / 2 + rr(-sh, sh) * .6, H / 2 + rr(-sh, sh) * .6); g.scale(cam.z, cam.z); g.translate(-cam.x, -cam.y);
  const edit = scene === 'play' && !run; board();
  for (const e of I) if (e.k === 'taihou' && !e.st) target(e.x, e.y, e.d, .8);
  if (hint) { g.setLineDash([10, 12]); g.lineWidth = 7; g.strokeStyle = '#f5384b'; for (const l of M.ans) { g.beginPath(); l.forEach((p, i) => i ? g.lineTo(...P(...p, 0)) : g.moveTo(...P(...p, 0))); g.stroke(); } g.setLineDash([]); M.ans.forEach((l, i) => { const p = P(...l[0], 0); circ(p[0], p[1], 15, '#f5384b'); g.fillStyle = '#fff'; g.font = '19px "Mochiy Pop One",sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(i + 1, p[0], p[1] + 1); }); }
  g.fillStyle = n ? '#0d0b2a66' : '#5a3d1a33'; g.beginPath(); for (const d of D) if (d.a < 1.2) { const b = DH * cos(d.a) * .5, c = -sin(d.th) * 11, s = cos(d.th) * 11, o = DH * sin(d.a), p = P(d.x - c, d.y - s, 0), q = P(d.x + c, d.y + s, 0), r = P(d.x + c + b + d.Fx * o, d.y + s - b + d.Fy * o, 0), t = P(d.x - c + b + d.Fx * o, d.y - s - b + d.Fy * o, 0); g.moveTo(...p); g.lineTo(...q); g.lineTo(...r); g.lineTo(...t); g.closePath(); } g.fill(); for (const e of I) shade1(e);
  for (const m of movers) { if (m.t === 'wave') { g.lineWidth = m.water ? 20 : 7; g.strokeStyle = m.water ? '#35c3e8' : '#fff'; g.globalAlpha = .75 * (1 - m.r / m.R * .6); g.beginPath(); for (let i = 0; i <= 30; i++) g.lineTo(...P(m.x + cos(i / 15 * PI) * m.r, m.y + sin(i / 15 * PI) * m.r, 0)); g.stroke(); g.globalAlpha = 1; } else circ(...P(m.x, m.y, 0), 15, '#0003', 8); }
  for (const d of D) { const f = d.st ? DH / 2 * sin(d.a) : 0; part(d.x + d.Fx * f, d.y + d.Fy * f, 0, () => domino(d)); }
  for (const e of I) if (e.z < -5) { const s = part; parcel(e); } else parcel(e);
  for (const m of movers) if (m.t === 'shell') part(m.x, m.y, m.z, () => { if (!m.to) { const p = P(m.x, m.y, m.z); circ(p[0], p[1], 14, '#2c2848'); circ(p[0] - 5, p[1] - 5, 4, '#8d88b8'); } else { pose(m.x, m.y, m.z, 1, 0, m.a, 1, 0, 0); pri(0, 0, -45, 13, 13, 62, '#f2edfb', 10); pri(0, 0, 17, 17, 1, 30, '#8a4bf0', 10); } }, 20);
  let ghost = null; if (edit && mouse.on && MODEL[tool]) { ghost = placeAt(); if (tool === 'taihou') target(ghost.x, ghost.y, ghost.d); g.globalAlpha = 1; flat(ghost.x - MO(tool).r, ghost.y - MO(tool).r, MO(tool).r * 2, MO(tool).r * 2, canItem(ghost) ? '#17b89088' : '#f5384b88'); parcel(ghost); }
  paintParts();
  const S0 = D.find(d => !d.st); if (edit && S0) { const p = P(S0.x, S0.y, DH); g.fillStyle = INK; g.fillRect(p[0] - 2, p[1] - 44, 4, 46); g.fillStyle = '#f5384b'; const b = sin(time * 6) * 3; g.beginPath(); g.moveTo(p[0] + 2, p[1] - 44); g.quadraticCurveTo(p[0] + 18, p[1] - 44 + b, p[0] + 34, p[1] - 34 - b); g.lineTo(p[0] + 2, p[1] - 20); g.fill(); }
  if (scene === 'play' && mouse.on) { if (edit && (tool === 'domino' || KATA[tool])) { const w = ground(mouse.x, mouse.y); g.lineWidth = 4; g.strokeStyle = canPut(w.x, w.y) ? INK : '#f5384b'; const r = KATA[tool] ? 95 : 13; g.beginPath(); for (let i = 0; i <= 20; i++) g.lineTo(...P(w.x + cos(i / 10 * PI) * r, w.y + sin(i / 10 * PI) * r, 0)); g.stroke(); } if (edit && tool === 'keshi') { const w = ground(mouse.x, mouse.y), p = P(w.x, w.y, 0); g.lineWidth = 4; g.strokeStyle = '#f5384b'; g.beginPath(); g.ellipse(p[0], p[1], 30, 17, 0, 0, 7); g.stroke(); }
    if (tool === 'yubi') { const h = hover(); if (h) { const p = P(h.x, h.y, h.k ? MO(h.k).h : DH); g.fillStyle = '#f5384b'; const b = sin(time * 9) * 4 - 8; g.beginPath(); g.moveTo(p[0], p[1] + b); g.lineTo(p[0] - 15, p[1] - 24 + b); g.lineTo(p[0] + 15, p[1] - 24 + b); g.fill(); } } }
  if (pokeAt && time - pokeAt.t < .45) { const t = (time - pokeAt.t) / .45, b = (1 - sin(min(1, t * 2) * HALF)) * 34, p = P(pokeAt.x - pokeAt.Fx * b, pokeAt.y - pokeAt.Fy * b, 22), a = atan2(...P(pokeAt.Fx, pokeAt.Fy, 0).reverse()); g.save(); g.translate(...p); g.rotate(a); g.fillStyle = '#ffd9b8'; g.strokeStyle = INK; g.lineWidth = 3; g.beginPath(); g.roundRect(-62, -13, 36, 32, 9); g.fill(); g.stroke(); g.beginPath(); g.roundRect(-40, -8, 40, 15, 8); g.fill(); g.stroke(); g.restore(); }      // ゆびで ツン
  for (const b of bits) { const p = P(b.x, b.y, b.z); if (!b.c) { g.globalAlpha = min(.8, b.t * 1.6); circ(p[0], p[1], b.s * (1.5 - b.t), '#fff'); g.globalAlpha = 1; } else { g.save(); g.translate(p[0], p[1]); g.rotate(b.r + b.t * 7); g.fillStyle = b.c; const s = b.s * min(1, b.t * 3); g.fillRect(-s / 2, -s / 2, s, s * .75); g.restore(); } }
}
function icon(c, k) {      // ボタンと 説明書の 小さい 絵
  const w = c.clientWidth || 40, h = c.clientHeight || 36, q = 2; c.width = w * q; c.height = h * q; g = c.getContext('2d'); g.setTransform(q, 0, 0, q, 0, 0); g.lineJoin = 'round'; const old = M, or = run; M = { night: 0 }; run = 0;
  if (k === 'domino') { const s = h / 62; g.translate(w / 2, h * .8); g.scale(s, s); [0, 1, 2].forEach(i => { const d = dom(i * 17 - 17, 0, 0, i * 20); part(d.x, 0, 0, () => domino(d)); }); }
  else { const o = MO(k), t = k === 'densha' ? 62 : k === 'kanransha' ? 132 : k === 'shiro' ? 124 : k === 'ahiru' ? 70 : k === 'tower' ? 250 : o.h + 20, s = min(h / (t * .85 + 24), w / (k === 'densha' ? 140 : k === 'kanransha' ? 112 : o.r * 3.3)); g.translate(w / 2, h - o.r * .9 * s - 2); g.scale(s, s); const e = item(k, 0, 0, 0); if (k === 'densha') e.x = 46; parcel(e); }
  paintParts(); M = old; run = or; g = main;
}

// ================= ボタン =================
const STAR = '<svg viewBox="0 0 24 24"%><path d="M12 2.5l2.9 6.2 6.7.8-5 4.6 1.4 6.7-6-3.4-6 3.4 1.4-6.7-5-4.6 6.7-.8z"/></svg>', stars = n => '<span class="st">' + [1, 2, 3].map(i => STAR.replace('%', i <= n ? ' class="y"' : '')).join('') + '</span>';
const SV = d => `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.3" stroke-linecap="round" stroke-linejoin="round">${d}</svg>`;
const TOOL = { keshi: ['消す', SV('<path d="M9 20h11M4 15l9-10 7 6-8 9H8z"/>')], yubi: ['指で押す', SV('<path d="M9 21c-3-2-5-5-5-7l3 1V5a1.7 1.7 0 0 1 3.4 0v6l7 1.500c2 .5 2.500 2 2 4L18 21z"/>')], uzu: ['うずまき', SV('<path d="M12 12c1.500-2 4 0 2.500 2.500-2 3-7 1.500-7-2.500 0-5 6-7 9.500-4 4 4 2 11-4 12"/>')], heart: ['ハート', SV('<path d="M12 20S3 14 3 8.500C3 4 9 3 12 7.500 15 3 21 4 21 8.500 21 14 12 20 12 20z"/>')], hoshi: ['星', SV('<path d="M12 2.500l2.900 6.200 6.700.8-5 4.600 1.400 6.700-6-3.400-6 3.400 1.400-6.700-5-4.600 6.700-.8z"/>')],
  otehon: ['お手本', SV('<path d="M4 19c3-9 6 2 9-5s3-7 7-9" stroke-dasharray="3 4"/>')], modosu: ['もどす', SV('<path d="M8 5L4 9l4 4M4 9h10a5 5 0 0 1 0 10H8"/>')], clear: ['全部消す', SV('<path d="M5 7h14M9 7V4h6v3M7 7l1 13h8l1-13"/>')], omakase: ['おまかせ', SV('<rect x="4" y="4" width="16" height="16" rx="3"/><path d="M8.500 8.500h0M15.500 15.500h0M12 12h0M15.500 8.500h0M8.500 15.500h0" stroke-width="3.500"/>')] };
function buttons() {
  if (scene !== 'play') return; stage.classList.toggle('run', run === 1 || (run === 2 && mode === 'st')); $('name').textContent = M.n; $('tip').textContent = mode === 'st' ? (run ? '' : M.tip) : mode === 'auto' ? (run ? '' : '好きなドミノを押してみて') : '';
  const list = mode === 'st' ? ['domino', 'keshi', 'modosu', 'otehon', 'clear'] : mode === 'auto' ? ['yubi', 'omakase'] : ['domino', 'keshi', 'yubi', 'uzu', 'heart', 'hoshi', ...SHIKAKE, 'modosu', 'omakase', 'clear'], key = list.join();
  if ($('tools').dataset.k !== key) { $('tools').dataset.k = key; $('tools').innerHTML = list.map(k => `<button type="button" data-t="${k}">${TOOL[k] ? TOOL[k][1] : '<canvas></canvas>'}${TOOL[k] ? TOOL[k][0] : k === 'domino' ? 'ドミノ' : MO(k).n}</button>`).join(''); $('tools').querySelectorAll('canvas').forEach(c => icon(c, c.parentNode.dataset.t)); }
  $('tools').querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.t === tool || (b.dataset.t === 'otehon' && hint)));
  $('go').hidden = run === 2 && mode === 'st'; $('go').innerHTML = run === 1 ? '早送り<kbd>スペース長押し</kbd>' : run === 2 ? (mode === 'auto' ? '次の大都市' : '立て直す') + '<kbd>スペース</kbd>' : 'たおす！<kbd>スペース</kbd>'; nums();
}
let lastN = ''; const nums = () => { const a = run ? count : D.length, t = run ? '建物としかけ ' + fallen() + '/' + total() : mode === 'st' ? '星3つは' + M.par + '個まで' : 'ドミノ', k = a + t; if (k === lastN) return; lastN = k; $('num').textContent = a; $('of').textContent = t; };
function start(m, s = 0) { audioOn(); scene = 'play'; stage.dataset.scene = 'play'; $('end').hidden = true; load(m, s); }
function home() { scene = 'title'; stage.dataset.scene = 'title'; stage.classList.remove('run'); $('end').hidden = true; $('stages').innerHTML = MACHI.map((m, i) => `<button type="button" data-s="${i}"><kbd>${i + 1}</kbd>${m.n}${stars(save.st[i] || 0)}</button>`).join(''); load('auto', 0); loop = time + .8; }
function book(on) { $('book').hidden = !on; paused = on; fast = false; pen = null; if (!on) return; $('paper').scrollTop = 0;
  if (!$('mono').innerHTML) { $('mono').innerHTML = SHIKAKE.map(k => `<li><canvas data-k="${k}"></canvas><span><b>${MO(k).n}</b>${MO(k).d}</span></li>`).join(''); } $('mono').querySelectorAll('canvas').forEach(c => icon(c, c.dataset.k)); $('how').querySelectorAll('canvas').forEach(c => howto(c, +c.dataset.p)); }
function howto(c, n) {      // 説明書の 3つの 絵
  const w = c.clientWidth, h = c.clientHeight; c.width = w * 2; c.height = h * 2; g = c.getContext('2d'); g.setTransform(2, 0, 0, 2, w, h * 1.12); const s = min(1, w / 230); g.scale(s, s); const old = M, or = run; M = { night: 0 }; run = 0;
  for (let i = 0; i < 8; i++) { const q = -72 + i * 18, d = dom(q, -q * .55 + (n === 2 ? 12 : 0), -.5, i * 6); if (n && i < (n === 1 ? 1 : 5)) { d.st = 1; d.a = n === 1 ? .3 : 1.33; d.Fx = cos(-.5); d.Fy = sin(-.5); } part(d.x, d.y, 0, () => domino(d)); }
  if (n === 2) { const e = item('biru', 74, -52); e.st = 1; e.a = .42; parcel(e); } paintParts();
  if (n < 2) { const p = n ? P(-104, 58, 24) : P(72, -40, 0); g.save(); g.translate(...p); g.fillStyle = '#fff'; g.strokeStyle = INK; g.lineWidth = 3; if (n) { g.rotate(-.1); g.fillStyle = '#ffd9b8'; g.beginPath(); g.roundRect(-40, -12, 34, 30, 9); g.fill(); g.stroke(); g.beginPath(); g.roundRect(-20, -7, 38, 14, 8); g.fill(); g.stroke(); } else { g.beginPath(); for (const q of [[0, 0], [0, 32], [8, 25], [14, 38], [21, 35], [15, 22], [25, 21]]) g.lineTo(...q); g.closePath(); g.fill(); g.stroke(); } g.restore(); }
  M = old; run = or; g = main; }
function useTool(k) {
  if (k === 'modosu') { if (run) standUp(); const u = undo.pop(); if (u) { restore(u); keepFree(); SND.set(); } else SND.no(); }
  else if (k === 'otehon') { if (run) standUp(); hint = !hint; }
  else if (k === 'clear') { if (run) standUp(); mark(); D = []; if (mode === 'free') I = []; regrid(); keepFree(); SND.don(.2); }
  else if (k === 'omakase') { if (mode === 'auto') return load('auto', 0); if (run) standUp(); mark(); D = []; I = []; M.ans = []; regrid(); omakase(); M.ans = []; keepFree(); SND.hey(); }
  else { if (run === 2) standUp(); tool = k; } buttons();
}
function act(b) { if (b === 'home') home(); else if (b === 'book') { audioOn(); book(true); } else if (b === 'shut') book(false); else if (b === 'mute') { mute = !mute; $('mute').setAttribute('aria-pressed', mute); } else if (b === 'go') go(); else if (b === 'again') standUp(); else if (b === 'otehon') { standUp(); hint = true; buttons(); } else if (b === 'next') { if (st < 5) start('st', st + 1); else start('auto'); } }
stage.addEventListener('click', e => { const b = e.target.closest('button'); if (!b) return; b.blur(); audioOn(); const d = b.dataset; if (d.s) start('st', +d.s); else if (d.m) start(d.m); else if (d.t) useTool(d.t); else if (d.b) act(d.b); });
$('go').addEventListener('pointerdown', () => { if (run === 1) fast = true; });
$('book').addEventListener('click', e => { if (e.target.id === 'book') book(false); });

// ================= マウスと キーボード =================
let drag = 0;      // 1 並べる / 2 消す / 3 町を 動かす
function erase(x, y) { let n = D.length + I.length; D = D.filter(d => hypot(d.x - x, d.y - y) > 24); if (mode === 'free') I = I.filter(e => !over(e, x, y, 0)); if (D.length + I.length !== n) { regrid(); SND.put(); } }
const pos = e => { const r = cv.getBoundingClientRect(); mouse.x = e.clientX - r.left; mouse.y = e.clientY - r.top; mouse.on = true; };
cv.addEventListener('pointerdown', e => {
  audioOn(); pos(e); if (scene !== 'play' || drag || paused) return; try { cv.setPointerCapture(e.pointerId); } catch (x) {} const w = ground(mouse.x, mouse.y);
  if (e.button === 1) { drag = 3; e.preventDefault(); return; }
  if (run === 2 && tool !== 'yubi') standUp(); if (run === 1 && mode === 'st') return;
  if (tool === 'yubi' && e.button === 0) { const h = hover(); if (h) push(h); return; } if (run || mode === 'auto') return;
  if (e.button === 2 || tool === 'keshi') { mark(); drag = 2; erase(w.x, w.y); }
  else if (tool === 'domino') { mark(); drag = 1; penDown(w.x, w.y); }
  else if (KATA[tool]) { mark(); draw(KATA[tool](clamp(w.x, 115, M.size - 115), clamp(w.y, 115, M.size - 115))); keepFree(); SND.set(); }
  else if (MODEL[tool]) { const q = placeAt(); if (!canItem(q)) { SND.no(); return; } mark(); D = D.filter(d => !over(q, d.x, d.y, 4)); I = I.filter(o => !MO(o.k).deco || hypot(o.x - q.x, o.y - q.y) > MO(tool).r + 16); I.push(q); regrid(); keepFree(); SND.set(); puff(q.x, q.y, 4, 8, 60); }
  nums();
});
cv.addEventListener('pointermove', e => {
  const x = mouse.x, y = mouse.y; pos(e); if (drag === 3) { cam.x -= (mouse.x - x) / cam.z; cam.y -= (mouse.y - y) / cam.z; touched = true; return; } const w = ground(mouse.x, mouse.y);
  if (drag === 1 && !e.shiftKey) { penTo(w.x, w.y); nums(); } if (drag === 2) { erase(w.x, w.y); nums(); }
});
const up = e => { if (drag === 1) { if (e.shiftKey) { const w = ground(mouse.x, mouse.y); penTo(w.x, w.y); } else if (pen.first) put(pen.x, pen.y, 0); pen = null; } if (drag === 1 || drag === 2) keepFree(); drag = 0; nums(); };
addEventListener('pointerup', e => { fast = keys[' '] && run === 1; if (drag) up(e); }); addEventListener('pointercancel', () => { drag = 0; pen = null; }); cv.addEventListener('pointerleave', () => { mouse.on = false; }); cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('wheel', e => { e.preventDefault(); if (scene !== 'play') return; pos(e); const X = (mouse.x - W / 2) / cam.z + cam.x, Y = (mouse.y - H / 2) / cam.z + cam.y; cam.z = clamp(cam.z * 2 ** (-clamp(e.deltaY, -200, 200) / 400), fit.z * .7, fit.z * 5); cam.x = X - (mouse.x - W / 2) / cam.z; cam.y = Y - (mouse.y - H / 2) / cam.z; touched = true; }, { passive: false });
addEventListener('keydown', e => {
  const k = e.key.length === 1 ? e.key.toLowerCase() : e.key; if ((e.metaKey || e.ctrlKey) && k !== 'z') return; if (e.repeat && !k.startsWith('Arrow')) { if (k === ' ') e.preventDefault(); return; } keys[k] = true;
  if (k === ' ' || k.startsWith('Arrow')) { if (paused && k !== ' ') return; e.preventDefault(); }
  if (k === 'h' || k === '?') { audioOn(); book(!paused); return; } if (paused) { if (k === 'Escape' || k === ' ' || k === 'Enter') { e.preventDefault(); book(false); } return; }
  if (scene === 'title') { if (k >= '1' && k <= '6') start('st', k - 1); else if (k === '7') start('free'); else if (k === '8') start('auto'); else if (k === ' ') start('st', clamp(save.st.findIndex(s => !(s > 1)) < 0 ? save.st.length : save.st.findIndex(s => !(s > 1)), 0, 5)); return; }
  audioOn(); if (k === ' ') { if (run === 1) fast = true; else if (drag) return; else if (run === 2 && mode === 'st') standUp(); else go(); }
  else if (k === 'Enter') { const b = $('btns').querySelector('.y'); if (!$('end').hidden && b && document.activeElement.tagName !== 'BUTTON') { e.preventDefault(); act(b.dataset.b); } } else if (drag) return; else if (k === 'r') { if (run) standUp(); } else if (k === 'z' && mode !== 'auto') useTool('modosu'); else if (k === 'Escape') home();
  else if (k === 't' && mode === 'free' && !run) { const w = ground(mouse.x, mouse.y), h = I.find(o => !MO(o.k).deco && over(o, w.x, w.y, 4)); if (h) { mark(); const t = item(h.k, h.x, h.y, (h.d + 1) % 4), rest = I; I = I.filter(o => o !== h); if (canItem(t)) { I.push(t); D = D.filter(d => !over(t, d.x, d.y, 4)); regrid(); keepFree(); SND.set(); } else { I = rest; undo.pop(); SND.no(); } } else { turn = (turn + 1) % 4; SND.set(); } }
});
addEventListener('keyup', e => { keys[e.key.length === 1 ? e.key.toLowerCase() : e.key] = false; if (e.key === ' ') fast = false; }); addEventListener('blur', () => { for (const k in keys) keys[k] = false; fast = false; });

// ================= 画面の 大きさと、毎回の 絵 =================
function size() {
  const r = stage.getBoundingClientRect(); W = max(1, r.width); H = max(1, r.height); DPR = min(2, devicePixelRatio || 1); cv.width = round(W * DPR); cv.height = round(H * DPR); const S = M.size, t = scene === 'title', lo = t ? 60 : mode === 'free' ? 150 : 92, hi = t ? 40 : 76;
  fit.z = min((W - 24) / (S * 1.6), (H - lo - hi) / (S * .9 + 64)) * (t ? 1.3 : 1); fit.x = 0; fit.y = S * .45 - 8 + (lo - hi) / 2 / fit.z;
}
let last = 0;
function frame(now) {
  requestAnimationFrame(frame); const dt = min(.05, (now - last) / 1000 || 0); last = now; if (paused) return;
  if (scene === 'title') { if (!run && time > loop) push(D[0]); if (run === 2 && time > loop) { load('auto', 0); loop = time + .8; } }
  const n = (fast && run === 1 ? SKIP : 1) * 2; for (let i = 0; i < n; i++) step(dt / 2);
  shake = max(0, shake - dt * 34);
  // カメラは たおれている 所へ 寄っていく（自分で 動かしたら ついていかない）
  const mv = 600 * dt / cam.z, kx = (keys.ArrowRight ? 1 : 0) - (keys.ArrowLeft ? 1 : 0), ky = (keys.ArrowDown ? 1 : 0) - (keys.ArrowUp ? 1 : 0); if (scene === 'play' && (kx || ky)) { cam.x += kx * mv; cam.y += ky * mv; touched = true; }
  if (!touched) { let X = fit.x, Y = fit.y, Z = fit.z; if (run === 2 && mode === 'st' && scene === 'play') { Z *= .84; Y += 92 / Z; } if (run === 1 && !calm && scene === 'play') { let a = 0, x = 0, y = 0; for (const e of D) if (e.st === 1) { a++; x += e.x; y += e.y; } for (const e of I) if (e.st === 1 || e.st === 3) { a += 3; x += e.x * 3; y += e.y * 3; } if (a) { const p = P(x / a, y / a, 0); X += (p[0] - X) * .6; Y += (p[1] - Y) * .6; Z *= 1.4; } } const s = 1 - Math.exp(-dt * (run === 1 ? 1.8 : 5)); cam.x += (X - cam.x) * s; cam.y += (Y - cam.y) * s; cam.z += (Z - cam.z) * s; }
  if (scene === 'play') nums(); render();
}
addEventListener('resize', () => { const z = cam.z / fit.z; size(); cam.z = fit.z * z; });
home(); requestAnimationFrame(frame);
if (document.fonts) document.fonts.ready.then(() => { lastN = ''; });
// 動作テスト用
window.DOMINO = { screen, draw, go, start, get s() { return { run, count, D, I, M, scene, mode, total: total(), fallen: fallen(), cam, fit }; }, step, save };
}
