import { memo, type ReactNode } from 'react';
import { edge, Socket } from './socket';
import { pipeline } from './content/pipeline';
import data from './generated/counter.json';
import trace from './generated/trace.json';

// The plate coordinates are local to a 180 by 180 square. Projecting the
// faces with one matrix keeps the etching aligned with the beveled edges.
const palette = pipeline.map((stage) => stage.color);
const rows = Array.from({ length: 12 }, (_, i) => i);
const bytes = data.artifact.deployedBytecode.slice(2).match(/../g)!;
const cells = Math.ceil(Math.sqrt(bytes.length));
// Batch cells with the same intensity. The highlighted write stays addressable.
const tiles = new Map<string, string>();
for (const [i, byte] of bytes.entries()) {
  const x = 2 + (i % cells) * 12;
  const y = 6 + Math.floor(i / cells) * 12;
  tiles.set(byte, (tiles.get(byte) ?? '') + `M${x} ${y}h8`);
}
// Project a byte's center from the same grid as the runtime face.
export function bytePosition(pc: number, x: number, y: number, width: number): [number, number] {
  const scale = width / 354;
  const u = 12 + ((6 + (pc % cells) * 12) * 13) / cells - 90;
  const v = 12 + ((6 + Math.floor(pc / cells) * 12) * 13) / cells - 90;
  return [x + scale * (u - v), y + scale * 0.45 * (u + v)];
}
export const write = trace.first.steps.find((s) => s.op === 'SSTORE')!;
const waveform = trace.first.steps
  .map(
    ({ stack }, i, all) =>
      (i ? 'L' : 'M') +
      (16 + Math.round((148 * i) / (all.length - 1))) +
      ' ' +
      (144 - Math.round((109 * stack) / trace.first.stack)),
  )
  .join(' ');

function Surface({ index }: { index: number }) {
  switch (index) {
    case 0:
      return (
        <>
          <path fill="url(#die-light)" stroke="none" d="M6 6h168v168H6z" />
          {[0, 90, 180, 270].map((angle) => (
            <use key={angle} href="#die-bus" transform={`rotate(${angle} 90 90)`} />
          ))}
          <rect x="26" y="26" width="128" height="128" rx="18" fill="#1d1412" stroke="#ffbc7d" />
          <rect
            x="30"
            y="30"
            width="120"
            height="120"
            rx="14"
            stroke="url(#rim)"
            strokeWidth="2.5"
            fill="url(#socket)"
          />
          <rect
            x="34"
            y="34"
            width="112"
            height="112"
            rx="11"
            stroke="#ffc28a"
            strokeOpacity=".48"
          />
          <path
            d="M46 38h23m42 0h23M38 46v23m0 42v23m8 8h23m42 0h23m8-8v-23m0-42V46"
            stroke="#ffe5b0"
            strokeDasharray="1 3"
            strokeWidth="2"
          />
          <g transform="translate(41 41) scale(2.33)" strokeLinejoin="round">
            <use href="#omega-die" x="2" y="2" fill="#491609" stroke="#210f09" strokeWidth="1" />
            <use href="#omega-die" x="1.25" y="1.25" fill="url(#rim)" stroke="#bd491e" />
            <use href="#omega-die" fill="url(#ember)" stroke="#ffe5b8" strokeWidth=".55" />
            <use href="#omega-die" className="ignition" fill="#fff1bd" stroke="none" />
          </g>
        </>
      );
    case 1:
      return rows.map((i) => (
        <g key={i} transform={'translate(' + (19 + i * 12) + ' 17)'}>
          <path d="M3.5 0V146" strokeWidth="7" opacity=".11" />
          <path
            d={'M3.5 ' + 16 * (i % 4) + 'V146'}
            strokeWidth="6.5"
            opacity=".94"
            strokeDasharray="6 3"
          />
        </g>
      ));
    case 2:
      return (
        <>
          <path
            d="M16 36H56L82 62H122L142 42V17M15 62H41L69 90H137L162 65M16 111H90L110 131V162M16 131H48L71 154H133V123L162 94M162 131V153H149"
            strokeWidth="2.5"
          />
          {[
            [30, 36],
            [97, 62],
            [142, 29],
            [35, 62],
            [79, 90],
            [126, 90],
            [162, 65],
            [44, 111],
            [110, 140],
            [30, 131],
            [79, 154],
            [133, 123],
            [162, 94],
            [162, 144],
          ].map(([x, y]) => (
            <circle key={x + '-' + y} cx={x} cy={y} r="4" strokeWidth="2.5" fill="#142e34" />
          ))}
        </>
      );
    case 3:
      return rows.map((i) => (
        <g
          key={i}
          transform={'translate(16 ' + (20 + i * 12.6) + ')'}
          fill="currentColor"
          stroke="none"
        >
          <rect width="13" height="6" opacity=".5" />
          <rect x="19" width={36 + 14 * (i % 5)} height="6" opacity=".88" />
          <rect x="120" width="26" height="6" opacity={i % 3 ? 0.48 : 1} />
        </g>
      ));
    case 4:
      // Route three blocks into their new order. The first moves to the end.
      return (
        <g strokeLinejoin="round">
          <path
            d="M28 37H64L98 71H150M28 84H64L104 44H150M28 134H74L104 104H150"
            opacity=".35"
            strokeDasharray="2 4"
          />
          <path d="M48 90H68L116 42H132M48 138H68L116 90H132" strokeWidth="4" />
          <path d="M48 42H64L116 138H132" stroke="#101724" strokeWidth="12" />
          <path d="M48 42H64L116 138H132" strokeWidth="4" />
          <path d="M19 28h32v28H19zm110 96h32v28h-32z" fill="currentColor" />
          <path
            d="M19 76h32v28H19zm110-48h32v28h-32zM19 124h32v28H19zm110-48h32v28h-32z"
            strokeWidth="3"
          />
          <path d="M25 42h20m90 96h20" stroke="#251c3c" strokeWidth="4" />
          <path d="M25 86h20m-20 8h14m96-56h20m-20 8h14M25 138h20m90-48h20" strokeWidth="4" />
        </g>
      );
    case 5:
      return (
        <g
          fill="currentColor"
          stroke="none"
          transform={'translate(12 12) scale(' + 13 / cells + ')'}
        >
          {Array.from(tiles, ([byte, path]) => (
            <path
              key={byte}
              d={path}
              stroke="currentColor"
              strokeWidth="8"
              opacity={0.15 + Number.parseInt(byte, 16) / 300}
            />
          ))}
          <rect
            data-pc={write.pc}
            x={1 + (write.pc % cells) * 12}
            y={1 + Math.floor(write.pc / cells) * 12}
            width="10"
            height="10"
            rx="1.4"
            stroke="white"
            strokeWidth="2"
            fill="#ffe295"
          />
        </g>
      );
    default:
      return (
        <>
          <path d="M17 17H163V163H17Z" fill="url(#trace-grid)" strokeOpacity=".5" />
          <path d={waveform} stroke="#071723" strokeWidth="7" />
          <path d={waveform} strokeWidth="3" />
          <path d="M20 157H160" strokeWidth="4" strokeDasharray="1 5" />
        </>
      );
  }
}

export function Etching() {
  return (
    <defs>
      <path
        id="omega-die"
        d="M2 38v-6h8C-5 17 5 2 21 2s26 15 11 30h8v6H25v-8c12-10 6-22-4-22S5 20 17 30v8Z"
      />
      <linearGradient id="ember" x2=".25" y2="1">
        <stop stopColor="#fff1bd" />
        <stop offset=".29" stopColor="#ffa255" />
        <stop offset=".65" stopColor="#ff6721" />
        <stop offset="1" stopColor="#ff3d08" />
      </linearGradient>
      <radialGradient id="die-light">
        <stop offset=".5" stopColor="#ff7a25" stopOpacity=".8" />
        <stop offset="1" stopColor="#ff6721" stopOpacity="0" />
      </radialGradient>
      <g id="die-bus">
        <path
          d="M20 14h9l9 9h104l9-9h9M28 11h7l9 9h14l5-5h54l5 5h14l9-9h7"
          stroke="#ffa85d"
          strokeWidth=".95"
        />
        <path d="M48 14h9m66 0h9M67 20h46" stroke="#ffdf9d" strokeWidth="2" strokeDasharray="2 2" />
        <path d="M52 24h76" stroke="#ffcd94" strokeWidth="3" strokeDasharray="1 3" />
      </g>
      <linearGradient id="rim" x2=".8" y2="1">
        <stop stopColor="#fff1d9" />
        <stop offset=".6" stopColor="#b3461e" />
        <stop offset="1" stopColor="#ffc492" />
      </linearGradient>
      <radialGradient id="socket">
        <stop stopColor="#bd511c" />
        <stop offset=".65" stopColor="#6a280e" />
        <stop offset="1" stopColor="#260f0a" />
      </radialGradient>
      <linearGradient id="edge-shade">
        <stop stopColor="white" stopOpacity=".2" />
        <stop offset=".49" stopColor="#040a13" stopOpacity=".6" />
        <stop offset=".5" stopColor="white" stopOpacity=".38" />
        <stop offset=".51" stopColor="#040a13" stopOpacity=".15" />
        <stop offset="1" stopColor="#040a13" stopOpacity=".75" />
      </linearGradient>
      <linearGradient id="polish" x2=".25" y2=".9">
        <stop stopColor="white" stopOpacity=".18" />
        <stop offset=".5" stopColor="#040a13" stopOpacity=".45" />
        <stop offset="1" stopColor="white" stopOpacity=".04" />
      </linearGradient>
      <pattern id="trace-grid" width="13" height="13" patternUnits="userSpaceOnUse">
        <path d="M0 13V0H13" stroke="#86dcff" strokeOpacity=".55" fill="none" />
      </pattern>
      <pattern
        id="plot"
        width="32"
        height="16"
        patternUnits="userSpaceOnUse"
        patternTransform="scale(1 .9)"
      >
        <path d="M0 0 32 16M0 16 32 0" fill="none" stroke="var(--grid)" strokeWidth=".65" />
        <circle cx="16" cy="8" r=".95" fill="var(--grid)" />
      </pattern>
      <radialGradient id="plot-edge">
        <stop offset=".47" stopColor="white" />
        <stop offset="1" stopColor="white" stopOpacity="0" />
      </radialGradient>
      <path
        id="face"
        d="M22 -3 190 -78Q196 -81 202 -78L370 -3Q376 0 370 3L202 78Q196 81 190 78L22 3Q16 0 22 -3Z"
      />
      <path id="edge" d={edge(12)} />
      <path id="leg" d="M28 12 189 84M203 84 364 12" />
      <g id="wafer-edge">
        <use href="#edge" y="3" fill="#08121d" />
        <use href="#edge" fill="currentColor" stroke="currentColor" />
        <use href="#edge" fill="url(#edge-shade)" />
        <use href="#leg" stroke="#101620" strokeWidth="7" strokeDasharray="1.6 3" opacity=".64" />
        <use href="#leg" y="5" stroke="currentColor" strokeWidth="1" />
        <use
          href="#leg"
          stroke="#0c1720"
          strokeWidth="5.5"
          strokeDasharray="0 19 24 78 31 55 12 180"
        />
        <use
          href="#leg"
          stroke="currentColor"
          strokeWidth="2.8"
          strokeDasharray="0 21 20 82 27 59 8 180"
        />
        <use href="#leg" stroke="#fffbe4" strokeWidth="1.6" strokeDasharray="1 20 5 98 10 130" />
        <path d="M193 81v10m6-10v10" stroke="#fff7d9" strokeOpacity=".52" />
      </g>
      <g id="pad">
        <circle cx="17" cy="17" r="3" fill="#0d171e" />
        <path d="M13 36V24M18 36V26M23 36V23H36M26 18H36M24 13H36" strokeWidth="1.4" />
      </g>
    </defs>
  );
}

export const Wafer = memo(function Wafer({
  index,
  children,
}: {
  index: number;
  children?: ReactNode;
}) {
  return (
    <>
      <use href="#face" className="shadow" y="17" fill="#010609" />
      <use href="#wafer-edge" />
      <use href="#face" fill="#07141c" />
      <use href="#face" fill="currentColor" fillOpacity=".19" />
      <use href="#face" fill="url(#polish)" stroke="currentColor" strokeWidth="1.6" />
      <g transform="matrix(1 .45 -1 .45 196 -81)" stroke="currentColor">
        <rect x="5" y="5" width="170" height="170" rx="5" strokeOpacity=".72" />
        <rect x="9" y="9" width="162" height="162" rx="2" strokeDasharray="1 4" />
        {children ?? <Surface index={index} />}
        {[0, 90, 180, 270].map((a) => (
          <use key={a} href="#pad" transform={'rotate(' + a + ' 90 90)'} />
        ))}
      </g>
    </>
  );
});

// The camera pans to make room for the labels as the stack opens. The
// socket and its grid share one world transform and never follow a wafer.
const ground = 386;
const spacing = 41;
const thickness = 15;
export const level = (i: number) => ground - spacing * (palette.length - i);

function camera(depth: number) {
  const closed = Math.max(0, -depth);
  const x = 200 + 83 * closed;
  const y = ground - 82 * closed;
  const zoom = 1 - 0.015 * closed;
  return { closed, x, y, zoom };
}
// Each SVG is a separate image. Translate its center in its own viewBox
// units, so scrolling never needs a DOM size measurement.
function project(x: number, y: number, scale: number, width: number, height: number) {
  const dx = 100 * (x / width - 0.5),
    dy = 100 * (y / height - 0.5);
  return 'translate3d(' + dx + '%,' + dy + '%,0) scale(' + scale + ')';
}
function substrate(depth: number) {
  const { x, y, zoom } = camera(depth);
  return project(x, y, zoom, 570, 500);
}

// At depth -1 each wafer sits on the one below. At 0 all wafers
// have lifted away from the socket. Positive depths peel off completed stages.
function position(i: number, depth: number, lift = 0) {
  const { closed, x: center, y, zoom } = camera(depth);
  const stage = Math.max(depth, 0);
  const passed = Math.min(1, Math.max(0, stage - i));
  const focus = Math.max(0, 1 - Math.abs(depth - i));
  const scale = zoom + 0.035 * focus - 0.18 * passed;
  const gap = spacing - (spacing - thickness) * Math.max(0, closed - lift);
  const height = (palette.length - i) * gap;
  const shift = y - level(i) - height * zoom - 26 * stage - 84 * passed - 6 * focus;
  const x = center + 165 * scale;
  return { passed, shift, x, transform: project(center, level(i) + shift, scale, 392, 200) };
}

// The first paint uses the same projection as scrolling, with a fixed camera.
const seats = palette.map((_, i) => {
  const order = palette.length - i - 1;
  return {
    transform: position(i, -1).transform,
    '--raised': position(i, -1, 1).transform,
    '--lag': order * 55 + 'ms',
    '--fall': 330 + order * 36 + 'ms',
  };
});

// A single stationary mesh keeps the isometric backdrop out of the
// animated socket's raster. The lines fade in the stroke itself.
const grid = Array.from({ length: 91 }, (_, i) => {
  const y = (250 + (i - 45) * 14.4).toFixed(1);
  return 'M-100 ' + y + 'l720 324M-100 ' + y + 'l720 -324';
}).join('');

export function Plates({
  selected,
  hovered,
  choose,
  highlight,
}: {
  selected: number;
  hovered: number | undefined;
  choose: (n: number) => void;
  highlight: (n: number | undefined) => void;
}) {
  const active = hovered ?? selected;
  return (
    <div className="plates" aria-hidden="true">
      <svg viewBox="0 0 570 500" fill="none">
        <Etching />
        <defs>
          <clipPath id="lid">
            <use href="#face" />
          </clipPath>
          <linearGradient id="reflection" x1="0" y1="0" x2="1" y2=".28">
            <stop stopColor="#ffda96" stopOpacity="0" />
            <stop offset=".34" stopColor="#ffda96" stopOpacity=".11" />
            <stop offset=".53" stopColor="#fff1cb" stopOpacity=".47" />
            <stop offset=".59" stopColor="#ffdea0" stopOpacity=".14" />
            <stop offset=".72" stopColor="#fff3da" stopOpacity=".24" />
            <stop offset="1" stopColor="#ffca85" stopOpacity="0" />
          </linearGradient>
          <radialGradient id="board-grid" gradientUnits="userSpaceOnUse" cx="260" cy="250" r="360">
            <stop offset=".45" stopColor="var(--grid)" />
            <stop offset="1" stopColor="var(--grid)" stopOpacity="0" />
          </radialGradient>
        </defs>
        <path d={grid} stroke="url(#board-grid)" strokeWidth=".68" />
      </svg>
      <svg
        className="board"
        viewBox="-89 -250 570 500"
        fill="none"
        style={{ transform: substrate(-1) }}
      >
        <Socket />
      </svg>
      {palette
        .map((color, i) => (
          <svg
            key={color}
            className="wafer"
            color={color}
            viewBox="0 -100 392 200"
            fill="none"
            strokeLinejoin="round"
            style={seats[i]}
            data-selected={i === active}
            data-hovered={i === hovered}
          >
            <g
              className="layer"
              data-plate={i}
              onClick={() => choose(i)}
              onMouseEnter={() => highlight(i)}
              onMouseLeave={() => highlight(undefined)}
            >
              <Wafer index={i} />
              <use
                href="#leg"
                className="edge-light"
                stroke="currentColor"
                strokeWidth="3"
                pointerEvents="none"
              />
              {i === 0 && (
                <g clipPath="url(#lid)" pointerEvents="none">
                  <rect
                    className="sheen"
                    x="-164"
                    y="-82"
                    width="158"
                    height="164"
                    fill="url(#reflection)"
                  />
                </g>
              )}
            </g>
          </svg>
        ))
        .toReversed()}
      <svg className="alignment" viewBox="0 0 570 500" fill="none">
        {palette.map((color, i) => (
          <g
            key={color}
            color={color}
            data-selected={i === active}
            data-hovered={i === hovered}
            transform={'translate(0 ' + level(i) + ')'}
          >
            <path data-leader={i} stroke="var(--guide)" />
            <circle data-pin={i} r="3.4" stroke="currentColor" strokeWidth="1.6" fill="#07141c" />
          </g>
        ))}
      </svg>
    </div>
  );
}

// A completed layer lifts away together with its leader. Progress leaves
// the active face in view and the matching HTML button in tab order.
export function paint(map: HTMLElement) {
  const base = map.querySelector<SVGSVGElement>('.board')!;
  const nodes = palette.map((_, i) => {
    const layer = map.querySelector<SVGGElement>('[data-plate="' + i + '"]')!;
    return {
      layer,
      image: layer.ownerSVGElement!,
      leader: map.querySelector<SVGPathElement>('[data-leader="' + i + '"]')!,
      lift: 0,
      pin: map.querySelector<SVGCircleElement>('[data-pin="' + i + '"]')!,
    };
  });
  // Only an interrupted landing needs a geometry read. Convert the
  // projected heights back to the proportions used by the scroll renderer.
  function interrupt() {
    const moving = nodes[0]!.image.getAnimations().length > 0;
    if (moving) {
      const socket = base.getScreenCTM()!;
      for (const [i, node] of nodes.entries()) {
        const height = (socket.f - node.image.getScreenCTM()!.f) / socket.a;
        const gap = height / (nodes.length - i);
        node.lift = Math.max(0, Math.min(1, (gap - thickness) / (spacing - thickness)));
      }
    }
    map.toggleAttribute('data-scrolled', true);
    return moving;
  }
  let previous = -1,
    previousLift = 0;
  function draw(depth: number, lift: number) {
    if (previous === depth && previousLift === lift) return;
    previousLift = lift;
    const start = Math.floor(Math.min(depth, previous));
    const labels = depth > -0.37;
    if (start < 0) {
      base.style.transform = substrate(depth);
      map.toggleAttribute('data-lifted', depth > -0.82);
      map.toggleAttribute('data-stages', labels);
    }
    previous = depth;
    // Earlier layers have already faded out in both frames.
    for (let i = Math.max(0, start); i < nodes.length; i++) {
      const { layer, image, leader, pin, lift: raised } = nodes[i]!;
      const { passed, shift, x, transform } = position(i, depth, lift * raised);
      image.style.transform = transform;
      image.style.opacity = String(1 - passed);
      layer.style.pointerEvents = passed === 1 ? 'none' : '';
      if (!labels) continue;
      leader.style.opacity = pin.style.opacity = String(1 - passed);
      leader.setAttribute('d', 'M' + x + ' ' + shift + 'H381L392 -18H397');
      pin.setAttribute('cx', String(x));
      pin.setAttribute('cy', String(shift));
    }
  }
  return { draw, interrupt };
}
