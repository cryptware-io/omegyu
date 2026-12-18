import { Arrow } from './arrow';
import { Link } from 'react-router';
export default function Missing() {
  return (
    <main className="missing wrap">
      <small>404 / Omegyu</small>
      <h1>Page not found</h1>
      <Link className="primary" to="/docs/">
        Open documentation <Arrow />
      </Link>
    </main>
  );
}
