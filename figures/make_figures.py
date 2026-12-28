"""Draws the figures (SVG), in English and in French. Python 3, no library.   python3 make_figures.py"""
INK, SOFT, LINE, BG = "#1f2a36", "#5b6876", "#d9dee4", "#ffffff"
BLUE, ORANGE, GREEN, RED = "#2563a8", "#d4691e", "#2f8557", "#b3372f"
TINT = {BLUE: "#e4eef8", ORANGE: "#fbeadd", GREEN: "#e2f1e8", RED: "#f8e3e1", SOFT: "#eef1f4"}
FONT = 'font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif"'


class Svg:
    def __init__(self, w, h, title):
        self.w, self.h, self.b = w, h, []
        self.title = title
    def add(self, s):
        self.b.append(s)
    def text(self, x, y, s, size=17, fill=INK, anchor="middle", weight=400, extra=""):
        self.add('<text x="%.1f" y="%.1f" font-size="%s" fill="%s" text-anchor="%s" font-weight="%s" %s>%s</text>'
                 % (x, y, size, fill, anchor, weight, extra, s))
    def rect(self, x, y, w, h, fill="none", stroke="none", r=8, sw=1.5, extra=""):
        self.add('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" rx="%s" fill="%s" stroke="%s" stroke-width="%s" %s/>'
                 % (x, y, w, h, r, fill, stroke, sw, extra))
    def path(self, d, stroke=INK, sw=2, fill="none", extra=""):
        self.add('<path d="%s" fill="%s" stroke="%s" stroke-width="%s" stroke-linecap="round" stroke-linejoin="round" %s/>'
                 % (d, fill, stroke, sw, extra))
    def line(self, x1, y1, x2, y2, stroke=INK, sw=2, extra=""):
        self.path("M%.1f %.1fL%.1f %.1f" % (x1, y1, x2, y2), stroke, sw, "none", extra)
    def save(self, name):
        heads = "".join('<marker id="a%s" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="4.6" markerHeight="4.6" '
                        'orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="%s"/></marker>' % (c[1:], c)
                        for c in (INK, SOFT, BLUE, ORANGE, GREEN, RED))
        with open(name, "w", encoding="utf-8") as f:
            f.write('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" role="img" %s><title>%s</title><defs>%s</defs>'
                    % (self.w, self.h, FONT, self.title, heads))
            f.write('<rect width="%d" height="%d" rx="14" fill="%s"/>' % (self.w, self.h, BG) + "\n".join(self.b) + "</svg>\n")


def arrow(c):
    return 'marker-end="url(#a%s)"' % c[1:]


# ---------------------------------------------------------------- the two knots
def crossings(a):
    """Regular continued fraction [a1, a2, ...]: twists between strands 2-3, then 1-2, then 2-3... Alternating."""
    return [(1 if i % 2 == 0 else 0) for i, n in enumerate(a) for _ in range(n)]

def draw_knot(s, a, x0, y0, step, gap, color):
    cs = crossings(a)
    y = [y0 + gap * k for k in range(4)]
    n = len(cs)
    x1 = x0 + step * n
    W = 5
    def strand(d, over):
        if over:
            s.path(d, BG, W + 9, extra='style="stroke-linecap:butt"')
        s.path(d, color, W)
    # the ends: 1-2 and 3-4 are joined on both sides
    for k in (0, 2):
        r = gap / 2
        s.path("M%.1f %.1fA%.1f %.1f 0 0 0 %.1f %.1f" % (x0, y[k], r, r, x0, y[k + 1]), color, W)
        s.path("M%.1f %.1fA%.1f %.1f 0 0 1 %.1f %.1f" % (x1, y[k], r, r, x1, y[k + 1]), color, W)
    for i, c in enumerate(cs):
        a0, b0 = x0 + step * i, x0 + step * (i + 1)
        m = (a0 + b0) / 2
        for k in range(4):
            if k not in (c, c + 1):
                s.line(a0, y[k], b0, y[k], color, W)
        down = "M%.1f %.1fC%.1f %.1f %.1f %.1f %.1f %.1f" % (a0, y[c], m, y[c], m, y[c + 1], b0, y[c + 1])
        up = "M%.1f %.1fC%.1f %.1f %.1f %.1f %.1f %.1f" % (a0, y[c + 1], m, y[c + 1], m, y[c], b0, y[c])
        first, second = (down, up) if c == 1 else (up, down)
        strand(first, False)
        strand(second, True)
    # number of crossings of each twist
    i = 0
    for j, t in enumerate(a):
        xa, xb = x0 + step * i + 4, x0 + step * (i + t) - 4
        yy = y[3] + 30
        s.path("M%.1f %.1fv6H%.1fv-6" % (xa, yy - 12, xb), SOFT, 1.5)
        s.text((xa + xb) / 2, yy + 14, str(t), 17, SOFT)
        i += t

def knots(L, name):
    s = Svg(960, 560, L["k_title"])
    s.text(480, 42, L["k_title"], 23, INK, weight=650)
    draw_knot(s, [5, 2, 4, 1, 1, 2, 3], 66, 84, 46, 34, BLUE)
    draw_knot(s, [4, 1, 4, 3, 2, 1, 3], 66, 292, 46, 34, ORANGE)
    s.text(66, 252, "943/173", 20, BLUE, "start", 650)
    s.text(894, 252, "943/173 = 5 + 1/(2 + 1/(4 + 1/(1 + 1/(1 + 1/(2 + 1/3)))))", 15, SOFT, "end")
    s.text(66, 460, "943/196", 20, ORANGE, "start", 650)
    s.text(894, 460, "943/196 = 4 + 1/(1 + 1/(4 + 1/(3 + 1/(2 + 1/(1 + 1/3)))))", 15, SOFT, "end")
    s.line(66, 484, 894, 484, LINE, 1.5)
    s.text(480, 514, L["k_same"], 17, INK, weight=600)
    s.text(480, 540, "1, −3, 8, −17, 31, −49, 71, −91, 108, −117, 115, −104, 85, −63, 41, −23, 11, −4, 1", 15, SOFT)
    s.save(name)


# ---------------------------------------------------------------- the two moves
def blocks(s, x, y, items, h=46):
    for kind, label, w in items:
        if kind == "t":
            s.line(x, y + h / 2, x + w, y + h / 2, SOFT, 3)
            s.add('<circle cx="%.1f" cy="%.1f" r="13" fill="%s" stroke="%s" stroke-width="1.5"/>' % (x + w / 2, y + h / 2, BG, SOFT))
            s.text(x + w / 2, y + h / 2 + 5, label, 14, SOFT)
        else:
            s.rect(x, y, w, h, TINT[kind], kind, 9, 2)
            s.text(x + w / 2, y + h / 2 + 6, label, 18, kind, weight=600)
        x += w
    return x

def moves(L, name):
    s = Svg(960, 640, L["m_title"])
    s.text(480, 42, L["m_title"], 23, INK, weight=650)
    def frame(y, h, title, sub):
        s.rect(30, y, 900, h, "none", LINE, 12, 1.5)
        s.text(54, y + 32, title, 18, INK, "start", 650)
        s.text(54, y + 57, sub, 15.5, SOFT, "start")
    A, B, C = ("k", BLUE), ("k", ORANGE), ("k", GREEN)
    frame(66, 236, L["m1"], L["m1s"])
    wA, wB, wC, t = 150, 110, 190, 64
    x0 = (960 - (wA + wB + wC + 2 * t)) / 2
    blocks(s, x0, 146, [(BLUE, "A", wA), ("t", "2", t), (ORANGE, "B", wB), ("t", "5", t), (GREEN, "C", wC)])
    blocks(s, x0, 236, [(GREEN, "C", wC), ("t", "5", t), (ORANGE, "B", wB), ("t", "2", t), (BLUE, "A", wA)])
    X = 960 - 170
    s.path("M%d 172C%d 190 %d 236 %d 254" % (x0 - 12, x0 - 44, x0 - 44, x0 - 14), SOFT, 2.2, extra=arrow(SOFT))
    frame(322, 236, L["m2"], L["m2s"])
    w, t = 190, 64
    x0 = (960 - (3 * w + 2 * t)) / 2
    blocks(s, x0, 402, [(BLUE, "n , 1 , −n", w), ("t", "2", t), (BLUE, "n , 0 , −n", w), ("t", "5", t), (BLUE, "n , 3 , −n", w)])
    blocks(s, x0, 492, [(ORANGE, "n* , 1 , −n*", w), ("t", "2", t), (ORANGE, "n* , 0 , −n*", w), ("t", "5", t), (ORANGE, "n* , 3 , −n*", w)])
    s.path("M%d 428C%d 446 %d 492 %d 510" % (x0 - 12, x0 - 44, x0 - 44, x0 - 14), SOFT, 2.2, extra=arrow(SOFT))
    s.text(480, 596, L["m_foot"], 16, INK)
    s.text(480, 620, L["m_foot2"], 16, INK)
    s.save(name)


# ---------------------------------------------------------------- the walk
def walk(seq, l):
    """Runs of T between two letters S. A state is None for (0 : 1) or x for (1 : x)."""
    S = lambda x: 0 if x is None else None if x == 0 else -pow(x, -1, l) % l
    x, runs = S(None), []
    for n in seq:
        runs.append((x, n))
        x = S(x if x is None else (x + n) % l)
    assert x is None
    return runs

def ruler(s, y, l, marks, label=True, x0=150, dx=33):
    for m in marks:
        s.rect(x0 + dx * m + 3, y - 15, dx - 6, 30, "#fff0b8", "#caa117", 6, 1.5)
    s.line(x0, y, x0 + dx * (l - 1), y, LINE, 2)
    for k in range(l):
        s.add('<circle cx="%.1f" cy="%.1f" r="3" fill="%s"/>' % (x0 + dx * k, y, SOFT))
        if label:
            s.text(x0 + dx * k, y - 24, str(k), 13.5, SOFT)

def parity(L, name):
    l, marks = 23, (11, 21)
    knots_ = [("943/173", [6, 2, 6, 3, 2, 4], BLUE), ("943/196", [5, 6, 2, 2, 4, 4], ORANGE)]
    s = Svg(960, 760, L["p_title"])
    s.text(480, 42, L["p_title"], 23, INK, weight=650)
    s.text(480, 70, L["p_sub"], 16, SOFT)
    y = 122
    x0, dx = 150, 33
    for kn, seq, col in knots_:
        s.text(30, y - 2, kn, 20, col, "start", 650)
        for k in range(l):
            s.text(x0 + dx * k, y - 2, str(k), 13.5, SOFT)
        y -= 14
        total = 0
        for i, (x, n) in enumerate(walk(seq, l)):
            y += 38
            ruler(s, y, l, marks, False)
            s.text(118, y + 5, "%d %s" % (n, L["steps"]), 14.5, SOFT, "end")
            c = 0
            if x is None:
                s.text(x0 + dx * 11, y - 4, L["rest"], 14, SOFT)
            else:
                pos, left = x, n
                while left:
                    go = min(left, l - pos)
                    end = pos + go
                    c += sum(1 for m in marks if pos <= m < end)
                    if end == l:                       # 22 -> 0: leave on the right, come back on the left
                        s.line(x0 + dx * pos, y, x0 + dx * 22 + 26, y, col, 4)
                        if left == go:
                            s.add('<circle cx="%.1f" cy="%.1f" r="7" fill="%s"/>' % (x0, y, col))
                        else:
                            s.line(x0 - 24, y, x0, y, col, 4)
                    else:
                        s.line(x0 + dx * pos, y, x0 + dx * end - 5, y, col, 4, arrow(col))
                    pos, left = end % l, left - go
                s.add('<circle cx="%.1f" cy="%.1f" r="6" fill="%s" stroke="%s" stroke-width="3"/>' % (x0 + dx * x, y, BG, col))
            total += c
            s.text(932, y + 6, str(c) if c else "·", 18, INK if c else SOFT, "end", 650 if c else 400)
        y += 40
        s.text(932, y, "%s %d : %s" % (L["total"], total, L["odd"] if total % 2 else L["even"]), 18, col, "end", 650)
        y += 66
    s.h = int(y - 14)
    s.save(name)


# ---------------------------------------------------------------- the plan of the proof
def plan(L, name):
    s = Svg(960, 620, L["f_title"])
    s.text(480, 42, L["f_title"], 23, INK, weight=650)
    def box(x, y, w, h, col, lines):
        s.rect(x, y, w, h, TINT[col], col, 10, 2)
        for i, t in enumerate(lines):
            s.text(x + w / 2, y + h / 2 + 6 + 23 * (i - (len(lines) - 1) / 2), t, 16.5, INK, weight=650 if i == 0 else 400)
    box(230, 70, 500, 64, BLUE, L["f1"])
    s.line(480, 134, 480, 160, SOFT, 2.2, arrow(SOFT))
    box(230, 164, 500, 64, BLUE, L["f2"])
    s.path("M480 228V246H250V270", SOFT, 2.2, extra=arrow(SOFT))
    s.path("M480 228V246H710V270", SOFT, 2.2, extra=arrow(SOFT))
    box(50, 274, 400, 64, ORANGE, L["f3"])
    box(510, 274, 400, 64, ORANGE, L["f4"])
    s.line(250, 338, 250, 362, SOFT, 2.2, arrow(SOFT))
    s.line(710, 338, 710, 362, SOFT, 2.2, arrow(SOFT))
    box(50, 366, 400, 88, ORANGE, L["f5"])
    box(510, 366, 400, 88, ORANGE, L["f6"])
    s.line(250, 454, 250, 478, SOFT, 2.2, arrow(SOFT))
    s.line(710, 454, 710, 478, SOFT, 2.2, arrow(SOFT))
    box(50, 482, 400, 64, RED, L["f7"])
    box(510, 482, 400, 64, RED, L["f8"])
    s.text(480, 588, L["f9"], 18, INK, weight=650)
    s.save(name)


EN = dict(
    k_title="Two different knots with the same Jones polynomial", k_same="Both have the same Jones polynomial, with coefficients:",
    m_title="The two moves of Lawrence and Rosenstein",
    m1="Move 1: put the pieces in the opposite order (Theorem 7.10)",
    m1s="The pieces A, B, C are not turned over. They must be “pivoting” together. Circles are twists.",
    m2="Move 2: replace n by n* everywhere, on the spot (Theorem 6.8)",
    m2s="All the blocks are built from one sequence n. The sequence n* is n, reversed, with the signs changed.",
    m_foot="Both moves keep the Jones polynomial. Conjecture 7.13 says that they explain every case",
    m_foot2="where two rational knots have the same Jones polynomial.",
    p_title="Count the marked steps: odd or even?", p_sub="Each line is one run of steps to the right, on 23 positions (after 22 comes 0). Two steps are marked.",
    steps="steps", rest="outside the ruler: nothing to count", total="Total", odd="odd", even="even",
    f_title="Plan of the proof",
    f1=["Same Jones polynomial, different knots", "943/173 and 943/196: exact computation"],
    f2=["No third knot has this polynomial", "so one single move would have to join them"],
    f3=["Suppose it is move 1", "943 = 23 × 41"], f4=["Suppose it is move 2", "with a sequence n"],
    f5=["Every piece has a numerator", "that is a multiple of 23 (or all of 41).", "Then the order cannot change a parity."],
    f6=["Then n itself gives a small knot,", "with determinant 23 or 41,", "and one of four precise polynomials."],
    f7=["The parities are different", "one is odd, the other is even"], f8=["No such knot exists", "all 62 fractions were checked"],
    f9="Neither move works: the conjecture is false.")
FR = dict(
    k_title="Deux nœuds différents, un même polynôme de Jones", k_same="Les deux ont le même polynôme de Jones, de coefficients :",
    m_title="Les deux coups de Lawrence et Rosenstein",
    m1="Coup 1 : remettre les morceaux dans l’ordre inverse (théorème 7.10)",
    m1s="Les morceaux A, B, C ne sont pas retournés. Ils doivent être « pivotants » entre eux. Les ronds sont des torsions.",
    m2="Coup 2 : remplacer n par n* partout, sur place (théorème 6.8)",
    m2s="Tous les blocs sont faits avec une même suite n. La suite n* est n lue à l’envers, avec les signes changés.",
    m_foot="Les deux coups gardent le polynôme de Jones. La conjecture 7.13 dit qu’ils expliquent tous les cas",
    m_foot2="où deux nœuds rationnels ont le même polynôme de Jones.",
    p_title="Compter les passages marqués : pair ou impair ?", p_sub="Chaque ligne est une série de pas vers la droite, sur 23 positions (après 22 vient 0). Deux passages sont marqués.",
    steps="pas", rest="hors de la règle : rien à compter", total="Total", odd="impair", even="pair",
    f_title="Plan de la preuve",
    f1=["Même polynôme de Jones, nœuds différents", "943/173 et 943/196 : calcul exact"],
    f2=["Aucun troisième nœud n’a ce polynôme", "donc un seul coup devrait les relier"],
    f3=["Supposons que ce soit le coup 1", "943 = 23 × 41"], f4=["Supposons que ce soit le coup 2", "avec une suite n"],
    f5=["Chaque morceau a un numérateur", "multiple de 23 (ou tous de 41).", "L’ordre ne peut alors pas changer une parité."],
    f6=["Alors n donne lui-même un petit nœud,", "de déterminant 23 ou 41,", "avec un polynôme précis parmi quatre."],
    f7=["Les parités sont différentes", "l’une est impaire, l’autre est paire"], f8=["Ce nœud n’existe pas", "les 62 fractions ont été vérifiées"],
    f9="Aucun des deux coups ne marche : la conjecture est fausse.")
# ---------------------------------------------------------------- prime factors: where can they go?
def factors(L, name):
    s = Svg(960, 560, L["g_title"])
    s.text(480, 42, L["g_title"], 23, INK, weight=650)
    s.text(480, 72, L["g_sub"], 17, SOFT)
    def block(x, y, w, t, col):
        s.rect(x, y, w, 56, col, col, 8)
        s.text(x + w / 2, y + 36, t, 22, BG, weight=700)
    def bx(x, y, w, h, col, lines):
        s.rect(x, y, w, h, TINT[col], col, 10, 2)
        for i, t in enumerate(lines):
            s.text(x + w / 2, y + h / 2 + 6 + 24 * (i - (len(lines) - 1) / 2), t, 16.5, INK, weight=650 if i == 0 else 400)
    # prime
    s.text(50, 122, L["g1"], 18, INK, "start", 650)
    block(80, 160, 120, "23", BLUE)
    s.line(200, 180, 336, 166, BLUE, 2.4, arrow(BLUE))
    s.line(200, 196, 336, 238, BLUE, 2.4, arrow(BLUE) + ' stroke-dasharray="7 7"')
    s.text(262, 252, L["g_or"], 16, SOFT, extra='font-style="italic"')
    bx(342, 138, 270, 52, BLUE, [L["g_b1"]])
    bx(342, 212, 270, 52, BLUE, [L["g_b2"]])
    s.line(612, 164, 664, 190, SOFT, 2.2, arrow(SOFT))
    s.line(612, 238, 664, 212, SOFT, 2.2, arrow(SOFT))
    bx(670, 160, 240, 82, GREEN, L["g_r1"])
    s.line(50, 292, 910, 292, LINE, 1.5)
    # 943
    s.text(50, 330, L["g2"], 18, INK, "start", 650)
    block(80, 352, 120, "23", BLUE)
    block(80, 426, 120, "41", ORANGE)
    s.line(200, 380, 336, 380, BLUE, 2.4, arrow(BLUE))
    s.line(200, 454, 336, 454, ORANGE, 2.4, arrow(ORANGE))
    bx(342, 348, 270, 64, BLUE, [L["g_b1"], "196 \u2212 173 = 23"])
    bx(342, 422, 270, 64, ORANGE, [L["g_b2"], L["g_calc"]])
    s.line(612, 380, 664, 406, SOFT, 2.2, arrow(SOFT))
    s.line(612, 454, 664, 428, SOFT, 2.2, arrow(SOFT))
    bx(670, 376, 240, 82, RED, L["g_r2"])
    s.text(480, 532, L["g_foot"], 16.5, SOFT)
    s.save(name)


# ---------------------------------------------------------------- the slope of the denominator
def slope(L, name):
    s = Svg(960, 500, L["s_title"])
    s.text(480, 42, L["s_title"], 23, INK, weight=650)
    X = lambda q: 80 + 300 * q
    Y = lambda v: 430 - 26 * v
    f = lambda q: 1 + q + 2 * q ** 2 + 2 * q ** 3 + q ** 4
    s.line(80, 430, 470, 430, SOFT, 1.6, arrow(SOFT))
    s.line(80, 430, 80, 84, SOFT, 1.6, arrow(SOFT))
    s.text(476, 452, "q", 17, SOFT, extra='font-style="italic"')
    s.text(96, 92, "S(q)", 17, SOFT, "start", extra='font-style="italic"')
    s.line(X(1), 430, X(1), Y(7), LINE, 2, 'stroke-dasharray="5 6"')
    s.line(80, Y(7), X(1), Y(7), LINE, 2, 'stroke-dasharray="5 6"')
    s.text(X(1), 452, "1", 17)
    s.text(66, Y(7) + 6, "7", 17, INK, "end")
    s.text(66, Y(1) + 6, "1", 17, INK, "end")
    pts = [i / 60 * 1.2 for i in range(61)]
    s.path("M" + "L".join("%.1f %.1f" % (X(q), Y(f(q))) for q in pts), BLUE, 4)
    t = lambda q: 7 + 15 * (q - 1)
    s.line(X(0.62), Y(t(0.62)), X(1.3), Y(t(1.3)), ORANGE, 3)
    s.add('<circle cx="%.1f" cy="%.1f" r="7" fill="%s"/>' % (X(1), Y(7), INK))
    s.text(X(0.86), Y(9.2), L["s_sl"], 17, ORANGE, "end", 650)
    y = 104
    for i, (h, d, col) in enumerate(L["s_steps"]):
        s.rect(510, y, 410, 82, TINT[col], col, 10, 2)
        s.text(528, y + 33, h, 17, INK, "start", 650)
        s.text(528, y + 60, d, 17, INK, "start")
        y += 94
    s.save(name)


# ---------------------------------------------------------------- the proof in four steps
def chain(L, name):
    s = Svg(960, 470, L["c_title"])
    s.text(480, 42, L["c_title"], 23, INK, weight=650)
    def box(x, y, w, h, col, lines):
        s.rect(x, y, w, h, TINT[col], col, 10, 2)
        for i, t in enumerate(lines):
            s.text(x + w / 2, y + h / 2 + 6 + 24 * (i - (len(lines) - 1) / 2), t, 16.5, INK, weight=650 if i == 0 else 400)
    for i, (ls, col) in enumerate(zip(L["c_top"], (BLUE, BLUE, BLUE))):
        box(40 + 310 * i, 76, 260, 84, col, ls)
        if i:
            s.line(40 + 310 * i - 50, 118, 40 + 310 * i - 8, 118, SOFT, 2.2, arrow(SOFT))
    s.path("M790 160V184H480V204", SOFT, 2.2, extra=arrow(SOFT))
    box(250, 210, 460, 84, ORANGE, L["c_mid"])
    s.path("M480 294V318H250V340", SOFT, 2.2, extra=arrow(SOFT))
    s.path("M480 294V318H710V340", SOFT, 2.2, extra=arrow(SOFT))
    box(50, 346, 400, 84, GREEN, L["c_l"])
    box(510, 346, 400, 84, GREEN, L["c_r"])
    s.save(name)


EN.update(
    g_title="Why a prime number has no twins", g_sub="If p/q and p/q\u2032 have the same Jones polynomial, p must divide (q\u2032 \u2212 q) \u00d7 (qq\u2032 \u2212 1).",
    g1="A prime number is one block: it goes into one box", g_or="or", g_b1="q\u2032 \u2212 q", g_b2="q \u00d7 q\u2032 \u2212 1",
    g_r1=["Same knot", "in both cases"], g2="943 = 23 \u00d7 41: two blocks, and each can go into its own box",
    g_calc="173 \u00d7 196 \u2212 1 = 41 \u00d7 827", g_r2=["Two different knots", "are possible"],
    g_foot="Possible, not certain: the rule gives candidates. For 943 the two knots do exist.",
    s_title="The slope remembers the fraction: the example of 2/7", s_sl="slope 15",
    s_steps=[("The polynomial of 2/7", "S(q) = 1 + q + 2q\u00b2 + 2q\u00b3 + q\u2074", BLUE), ("Its height at q = 1", "1 + 1 + 2 + 2 + 1 = 7, the denominator", SOFT),
             ("Twice its slope at q = 1", "2 \u00d7 15 = 30, and 30 = 4 \u00d7 7 + 2: remainder 2", ORANGE), ("The same remainder, from 2 alone", "2 \u00d7 4 = 7 + 1, so 1/2 is 4, and 4 \u2212 2 = 2", GREEN)],
    c_title="The proof, step by step",
    c_top=[["Same polynomial", "for a/p and b/p"], ["Same slope", "at q = 1"], ["Same remainder", "1/a \u2212 a = 1/b \u2212 b, modulo p"]],
    c_mid=["p divides (a \u2212 b) \u00d7 (ab + 1)", "p is prime: it divides one of the two factors"],
    c_l=["p divides a \u2212 b", "the fractions differ by a whole number"], c_r=["p divides ab + 1", "the case already known"])
FR.update(
    g_title="Pourquoi un nombre premier n\u2019a pas de jumeaux", g_sub="Si p/q et p/q\u2032 ont le même polynôme de Jones, p divise (q\u2032 \u2212 q) \u00d7 (qq\u2032 \u2212 1).",
    g1="Un nombre premier est un seul bloc : il va dans une seule boîte", g_or="ou", g_b1="q\u2032 \u2212 q", g_b2="q \u00d7 q\u2032 \u2212 1",
    g_r1=["Même nœud", "dans les deux cas"], g2="943 = 23 \u00d7 41 : deux blocs, et chacun peut aller dans sa boîte",
    g_calc="173 \u00d7 196 \u2212 1 = 41 \u00d7 827", g_r2=["Deux nœuds différents", "sont possibles"],
    g_foot="Possibles, pas certains : la règle donne des candidats. Pour 943, les deux nœuds existent bien.",
    s_title="La pente se souvient de la fraction : l\u2019exemple de 2/7", s_sl="pente 15",
    s_steps=[("Le polynôme de 2/7", "S(q) = 1 + q + 2q\u00b2 + 2q\u00b3 + q\u2074", BLUE), ("Sa hauteur en q = 1", "1 + 1 + 2 + 2 + 1 = 7, le dénominateur", SOFT),
             ("Deux fois sa pente en q = 1", "2 \u00d7 15 = 30, et 30 = 4 \u00d7 7 + 2 : reste 2", ORANGE), ("Le même reste, à partir de 2 seul", "2 \u00d7 4 = 7 + 1, donc 1/2 vaut 4, et 4 \u2212 2 = 2", GREEN)],
    c_title="La preuve, étape par étape",
    c_top=[["Même polynôme", "pour a/p et b/p"], ["Même pente", "en q = 1"], ["Même reste", "1/a \u2212 a = 1/b \u2212 b, modulo p"]],
    c_mid=["p divise (a \u2212 b) \u00d7 (ab + 1)", "p est premier : il divise l\u2019un des deux facteurs"],
    c_l=["p divise a \u2212 b", "les fractions diffèrent d\u2019un nombre entier"], c_r=["p divise ab + 1", "le cas déjà connu"])


# ---------------------------------------------------------------- the golden family: one polynomial, two readings
def golden(L, name):
    s = Svg(960, 640, L["d_title"])
    s.text(480, 42, L["d_title"], 23, INK, weight=650)
    s.text(480, 72, L["d_sub"], 17, SOFT)
    # the matrix
    x0, y0, c = 290, 104, 200
    for i in range(2):
        for j in range(2):
            col = BLUE if i == j else ORANGE
            s.rect(x0 + j * c, y0 + i * 96, c - 8, 88, TINT[col], col, 10, 2)
    s.text(x0 + c / 2 - 4, y0 + 40, L["d_j"], 18, INK, weight=650)
    s.text(x0 + c / 2 - 4, y0 + 64, L["d_knot"], 15, SOFT)
    s.text(x0 + 3 * c / 2 - 4, y0 + 96 + 40, L["d_j"], 18, INK, weight=650)
    s.text(x0 + 3 * c / 2 - 4, y0 + 96 + 64, L["d_knot"], 15, SOFT)
    s.text(x0 + 3 * c / 2 - 4, y0 + 40, L["d_s"], 18, INK, weight=650)
    s.text(x0 + 3 * c / 2 - 4, y0 + 64, L["d_frac"], 15, SOFT)
    s.text(x0 + c / 2 - 4, y0 + 96 + 40, L["d_s"], 18, INK, weight=650)
    s.text(x0 + c / 2 - 4, y0 + 96 + 64, L["d_frac"], 15, SOFT)
    s.path("M%d %dC%d %d %d %d %d %d" % (x0 - 14, y0 + 44, x0 - 70, y0 + 70, x0 - 70, y0 + 118, x0 - 14, y0 + 140), GREEN, 2.6, extra=arrow(GREEN))
    s.text(x0 - 84, y0 + 70, L["d_gold1"], 16, GREEN, "end", 650)
    s.text(x0 - 84, y0 + 92, "a\u00b2 + a \u2261 1", 16, GREEN, "end", 650)
    s.text(x0 - 84, y0 + 114, L["d_gold2"], 15, SOFT, "end")
    # the example s = 11
    s.text(480, 350, L["d_ex"], 18, INK, weight=650)
    J = [1, 2, 2, 2, 2, 1, 1]
    W = 30
    def bars(x, col, lab, lab2):
        for k, v in enumerate(J):
            s.rect(x + k * (W + 8), 520 - 40 * v, W, 40 * v, TINT[col], col, 4, 1.6)
        s.text(x + 3.5 * (W + 8) - 4, 548, lab, 16, INK, weight=650)
        s.text(x + 3.5 * (W + 8) - 4, 570, lab2, 15, SOFT)
    bars(110, BLUE, L["d_left"], L["d_left2"])
    bars(590, ORANGE, L["d_right"], L["d_right2"])
    s.text(480, 470, "=", 44, INK, weight=650)
    s.text(480, 500, L["d_unit"], 15, SOFT)
    s.text(480, 614, L["d_foot"], 16, SOFT)
    s.save(name)

EN.update(
    d_title="A knot and a fraction with the same polynomial", d_sub="Both live in the same 2 \u00d7 2 matrix, in different places",
    d_j="Jones", d_knot="of the knot", d_s="Fraction", d_frac="quantum denominator",
    d_gold1="When", d_gold2="(the golden ratio)",
    d_ex="Example: s = 11, a = 3, since 3\u00b2 + 3 = 12 \u2261 1 (mod 11)",
    d_left="Jones of the knot 11/(\u22123)", d_left2="coefficients 1 2 2 2 2 1 1",
    d_right="Quantum denominator of 2/11", d_right2="q\u2076 + 2q\u2075 + 2q\u2074 + 2q\u00b3 + 2q\u00b2 + q + 1",
    d_unit="up to the factor u", d_foot="Proved for every s and a with a\u00b2 + a \u2261 1, and checked by Lean, with its converse.")
FR.update(
    d_title="Un nœud et une fraction, un même polynôme", d_sub="Tous deux vivent dans la même matrice 2 \u00d7 2, à des places différentes",
    d_j="Jones", d_knot="du nœud", d_s="Fraction", d_frac="dénominateur quantique",
    d_gold1="Quand", d_gold2="(le nombre d\u2019or)",
    d_ex="Exemple : s = 11, a = 3, car 3\u00b2 + 3 = 12 \u2261 1 (mod 11)",
    d_left="Jones du nœud 11/(\u22123)", d_left2="coefficients 1 2 2 2 2 1 1",
    d_right="Dénominateur quantique de 2/11", d_right2="q\u2076 + 2q\u2075 + 2q\u2074 + 2q\u00b3 + 2q\u00b2 + q + 1",
    d_unit="au facteur u près", d_foot="Prouvé pour tous s et a tels que a\u00b2 + a \u2261 1, et vérifié par Lean, avec sa réciproque.")


if __name__ == "__main__":
    for L, e in ((EN, ""), (FR, "_fr")):
        knots(L, "knots%s.svg" % e)
        moves(L, "moves%s.svg" % e)
        parity(L, "parity%s.svg" % e)
        plan(L, "plan%s.svg" % e)
        factors(L, "factors%s.svg" % e)
        slope(L, "slope%s.svg" % e)
        chain(L, "chain%s.svg" % e)
        golden(L, "golden%s.svg" % e)
