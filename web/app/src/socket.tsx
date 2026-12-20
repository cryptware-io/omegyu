import { memo } from 'react';

// Extrude the same rounded face to the underside of a wafer or the board.
export function edge(depth: number) {
  return 'M19 0v' + depth + 'q0 2 3 3l168 75q6 3 12 0l168 -75q3 -1 3 -3V0L196 78Z';
}

// Same projection as a wafer. From a left edge, u runs along the row of
// leads, v points out of the socket and z increases down towards the board.
// The two rear rows recede in y, but their feet still bend down.
const board = 20;
// Leave the corners free of the returning bend on the rear lead.
const pitch = 8.4;
const reach = 20;
// The straight portion of the face runs from (22,3) to (190,78).
const span = 190 - 22;
const slope = (78 - 3) / span;
const mid = board / 2;
const pins = Array.from({ length: 18 }, (_, i) => span / 2 + pitch * (i - 8.5));
const width = 4.8;
type Corner = [number, number]; // outward distance, height below the socket
const top: Corner[] = [
  [0, mid - 1],
  [8, mid - 1],
  [10, mid + 1],
  [10, board - 4],
  [12, board - 2],
  [reach, board - 2],
];
const underside: Corner[] = [
  [0, mid + 1],
  [7, mid + 1],
  [8, mid + 2],
  [8, board - 3],
  [11, board],
  [reach, board],
];

function point(u: number, [v, z]: Corner, side: number) {
  return [(22 + u - v).toFixed(2), (z + side * (3 + slope * (u + v))).toFixed(2)].join(' ');
}

function Contacts({ rear }: { rear: boolean }) {
  const side = rear ? -1 : 1;
  const id = rear ? 'rear-lead' : 'front-lead';
  const high = (corner: Corner) => point((side * width) / 2, corner, side);
  const low = (corner: Corner) => point((-side * width) / 2, corner, side);
  const profile = [...top, ...underside.toReversed()];
  const copper = ['#ffca7c', '#ffefba', '#bd6c30', '#f3a94d', '#ffda8c', '#915024'];
  return (
    <g>
      <defs>
        <g id={id} strokeLinejoin="round" strokeWidth=".45">
          <path d={'M' + profile.map(high).join('L') + 'Z'} fill="#854522" stroke="#5f321b" />
          {/* Each band joins corresponding edges of a single bent strip. */}
          {profile.map((a, i) => {
            const b = profile[(i + 1) % profile.length]!;
            // Only draw outward-facing bands. A rear lead exposes the
            // inside of the bend, while its upper surface stays on top.
            if (2 * slope * (b[0] - a[0]) + side * (b[1] - a[1]) <= 0) return null;
            const fill = copper[i] ?? '#995525';
            return (
              <path
                key={i}
                d={'M' + [low(a), low(b), high(b), high(a)].join('L') + 'Z'}
                fill={fill}
                stroke={fill}
              />
            );
          })}
        </g>
      </defs>
      {(rear ? pins.toReversed() : pins).map((u) => (
        <use key={u} href={'#' + id} x={u} y={side * slope * u} />
      ))}
    </g>
  );
}

// Flat board coordinates. Each route leaves the toe along one grid axis,
// turns across the board and ends in a round pad. Project the entire plane,
// including the pad, before mirroring it about the socket.
// Move each bend along its trace without changing either segment total.
const diagonal = 68;
const across = 21;
const bends = [12, 17, 24, 34, 45, 52, 49, 41, 36];

function Tracks() {
  return bends.map((run, i) => {
    const u = pins[2 * i]!;
    const x = 22 + u - reach;
    const y = u + reach + 3 / slope;
    const end = diagonal - run;
    return (
      <g key={u}>
        <path
          fill="none"
          d={'M' + x + ' ' + y + 'l-' + run + ' ' + run + 'h-' + across + 'l-' + end + ' ' + end}
        />
        <circle
          cx={x - diagonal - across}
          cy={y + diagonal}
          r="4.6"
          fill="var(--paper)"
          strokeWidth="1.8"
        />
        <circle cx={x - diagonal - across} cy={y + diagonal} r="1.9" stroke="none" />
      </g>
    );
  });
}

export const Socket = memo(function Socket() {
  return (
    <g className="chip-package" pointerEvents="none" strokeLinejoin="round">
      <g transform="translate(196 0) scale(1.1715) translate(-196 0)">
        <defs>
          <path id="socket-edge" d={edge(board)} />
          <linearGradient id="signal" gradientUnits="userSpaceOnUse" x2="0" y1="144" y2="202">
            <stop stopColor="var(--guide)" />
            <stop offset="1" stopColor="light-dark(#267588, #7ed1e5)" className="signal-end" />
          </linearGradient>
          <g id="wires">
            <Tracks />
          </g>
          <g id="pair">
            <use href="#wires" />
            <use href="#wires" transform="translate(392 0) scale(-1 1)" />
          </g>
          <g id="front">
            <Contacts rear={false} />
          </g>
          <g id="rear">
            <Contacts rear />
          </g>
          <pattern id="pads" width="7" height="7" patternUnits="userSpaceOnUse">
            <rect x="1" y="1" width="4.6" height="4.6" rx="1" fill="#091519" />
            <circle cx="3" cy="3" r="1.65" fill="#d99a59" />
            <circle cx="2.6" cy="2.5" r=".8" fill="#ffe6aa" />
          </pattern>
        </defs>
        <g
          className="traces"
          transform={'translate(0 ' + board + ') scale(1 ' + slope + ')'}
          stroke="url(#signal)"
          fill="url(#signal)"
          strokeWidth="2.2"
        >
          <use href="#pair" />
          <use href="#pair" transform="scale(1 -1)" stroke="var(--guide)" fill="var(--guide)" />
          <g className="power" strokeLinecap="round" fill="none">
            <use href="#pair" />
            <use href="#pair" transform="scale(1 -1)" />
          </g>
        </g>
        <use href="#rear" />
        <use href="#rear" transform="translate(392 0) scale(-1 1)" />
        <use href="#socket-edge" fill="#275864" stroke="#4b767a" />
        <use href="#socket-edge" fill="url(#edge-shade)" />
        <use href="#face" fill="#102a30" stroke="#61918f" strokeWidth="1.25" />
        <g transform="matrix(1 .45 -1 .45 196 -81)">
          <rect x="7" y="7" width="166" height="166" rx="5" stroke="#77abae" strokeWidth="1.3" />
          <rect
            x="16"
            y="16"
            width="148"
            height="148"
            rx="3"
            stroke="#436161"
            strokeWidth="4"
            fill="url(#pads)"
          />
          <rect
            x="66"
            y="66"
            width="48"
            height="48"
            rx="2"
            fill="#0c232b"
            stroke="#466a6a"
            strokeWidth="2"
          />
          <path d="M74 91h32M90 74v32" stroke="#739a9f" strokeWidth="2" />
        </g>
        <use href="#front" />
        <use href="#front" transform="translate(392 0) scale(-1 1)" />
      </g>
    </g>
  );
});
