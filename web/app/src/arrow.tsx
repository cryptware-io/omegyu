const angle = { right: 0, left: 180, down: 90, external: -45 };
export function Arrow({ direction = 'right' }: { direction?: keyof typeof angle }) {
  return (
    <svg
      className="arrow"
      width="18"
      height="18"
      viewBox="0 0 20 20"
      fill="none"
      aria-hidden="true"
    >
      <path
        transform={'rotate(' + angle[direction] + ' 10 10)'}
        d="M3 10h14M11 4l6 6-6 6"
        stroke="currentColor"
        strokeWidth="1.6"
        strokeLinecap="round"
        strokeLinejoin="round"
      />
    </svg>
  );
}
